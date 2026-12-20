/-
  The brick wall of OEIS A395531, and a proof of Udovenko's conjecture (May 2026).

  Bricks of length 1, 2, 3, ... are put on a wall, one after the other.
  Each brick goes on the highest row where it has bricks (or the ground)
  directly below it along its full length.
  a(n) = length of the leftmost brick of row n.

  Theorem: if n = a(m), then a(n) = n(n+3)/2 - m.

  Only the Lean 4 core library is used (no Mathlib).
-/
namespace Bricks

/-! ## The model -/

/-- Brick `b` fits on row `r` when `r` is the ground row, or when the row below is
    wide enough. `W r` is the total length of the bricks that are on row `r`. -/
def Fits (W : Nat → Nat) (b r : Nat) : Prop := r = 1 ∨ (2 ≤ r ∧ W r + b ≤ W (r - 1))

/-- Examine rows `k+1, k, ..., 2` from the top. Return the first row where the brick fits.
    If there is none, return row 1. -/
def search (W : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => if W (k + 2) + b ≤ W (k + 1) then k + 2 else search W b k

/-- `width t r` = width of row `r` after bricks `1, ..., t`. -/
def width : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, r =>
    if r = search (width t) (t + 1) (t + 1) then width t r + (t + 1) else width t r

/-- The row that receives brick `b`. -/
def row (b : Nat) : Nat := search (width (b - 1)) b b

/-- Brick `b` is the leftmost brick of row `n`: it is put on row `n`, and row `n` was empty. -/
def Leftmost (n b : Nat) : Prop := 1 ≤ b ∧ row b = n ∧ width (b - 1) n = 0

/-! ## The search is correct: it gives the highest row where the brick fits -/

theorem search_pos (W b) : ∀ k, 1 ≤ search W b k
  | 0 => by simp [search]
  | k + 1 => by
    unfold search
    split
    · omega
    · exact search_pos W b k

theorem search_le (W b) : ∀ k, search W b k ≤ k + 1
  | 0 => by simp [search]
  | k + 1 => by
    unfold search
    split
    · omega
    · have := search_le W b k
      omega

theorem search_fits (W b) : ∀ k, Fits W b (search W b k)
  | 0 => by simp [search, Fits]
  | k + 1 => by
    unfold search
    split
    · rename_i h
      right
      exact ⟨by omega, h⟩
    · exact search_fits W b k

theorem search_max (W b) : ∀ k r, r ≤ k + 1 → Fits W b r → r ≤ search W b k
  | 0, r, h, _ => by simp [search]; omega
  | k + 1, r, h, hf => by
    unfold search
    split
    · omega
    · rename_i hn
      by_cases hr : r = k + 2
      · subst hr
        rcases hf with h1 | ⟨_, h2⟩
        · omega
        · exact absurd h2 hn
      · exact search_max W b k r (by omega) hf

theorem search_eq {W b k r} (h1 : Fits W b r) (h2 : r ≤ k + 1)
    (h3 : ∀ r', r < r' → ¬ Fits W b r') : search W b k = r := by
  have a1 := search_max W b k r h2 h1
  have a2 := search_fits W b k
  by_cases h : r < search W b k
  · exact absurd a2 (h3 _ h)
  · omega

theorem width_zero_of_lt : ∀ t r, t < r → width t r = 0
  | 0, r, _ => rfl
  | t + 1, r, h => by
    have h0 := width_zero_of_lt t r (by omega)
    unfold width
    split
    · rename_i hr
      -- the brick cannot go higher than row t+1
      have hf := search_fits (width t) (t + 1) (t + 1)
      rw [← hr] at hf
      rcases hf with h1 | ⟨_, h2⟩
      · omega
      · have := width_zero_of_lt t
        by_cases h3 : t < r - 1
        · have := this (r - 1) h3
          omega
        · omega
    · exact h0

/-- Specification: brick `t+1` goes on the highest row where it fits. -/
theorem row_spec (t : Nat) :
    Fits (width t) (t + 1) (row (t + 1)) ∧
    ∀ r, Fits (width t) (t + 1) r → r ≤ row (t + 1) := by
  refine ⟨search_fits _ _ _, fun r hr => ?_⟩
  apply search_max _ _ _ _ _ hr
  rcases hr with h1 | ⟨h1, h2⟩
  · omega
  · by_cases h3 : t < r - 1
    · have := width_zero_of_lt t (r - 1) h3
      omega
    · omega

theorem width_succ (t r : Nat) :
    width (t + 1) r = if r = row (t + 1) then width t r + (t + 1) else width t r := rfl

theorem width_mono_succ (t r : Nat) : width t r ≤ width (t + 1) r := by
  rw [width_succ]; split <;> omega

theorem width_mono {t t' : Nat} (r : Nat) (h : t ≤ t') : width t r ≤ width t' r := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (width_mono_succ _ _)

/-! ## Passes: bricks come in runs that climb rows 1, 2, ..., p -/

/-- Free length on top of row `r`. -/
def gap (t r : Nat) : Nat := width t r - width t (r + 1)

/-- A moment where a new pass starts. -/
structure Ready (t : Nat) : Prop where
  desc : ∀ r, 1 ≤ r → width t (r + 1) ≤ width t r
  small : ∀ r, 1 ≤ r → width t r ≤ width t (r + 1) + t

/-- `p` is the first row with no free length. -/
structure Stop (t p : Nat) : Prop where
  pos : 1 ≤ p
  zero : gap t p = 0
  first : ∀ q, 1 ≤ q → q < p → 0 < gap t q

theorem pass_widths {t p} (hr : Ready t) (hp : Stop t p) : ∀ i, i ≤ p →
    (∀ r, width (t + i) r = width t r + if 1 ≤ r ∧ r ≤ i then t + r else 0) ∧
    (1 ≤ i → row (t + i) = i)
  | 0, _ => by
    refine ⟨fun r => ?_, by omega⟩
    have : ¬ (1 ≤ r ∧ r ≤ 0) := by omega
    rw [if_neg this]
    rfl
  | i + 1, hi => by
    have ih := (pass_widths hr hp i (by omega)).1
    have key : row (t + i + 1) = i + 1 := by
      unfold row
      simp only [Nat.add_sub_cancel]
      apply search_eq
      · by_cases h0 : i = 0
        · left; omega
        · right
          refine ⟨by omega, ?_⟩
          have e1 := ih (i + 1)
          have e2 := ih i
          have g := hp.first i (by omega) (by omega)
          have n1 : ¬ (1 ≤ i + 1 ∧ i + 1 ≤ i) := by omega
          have n2 : (1 ≤ i ∧ i ≤ i) := by omega
          simp only [n1, n2, if_false, if_true, and_self] at e1 e2
          simp only [Nat.add_sub_cancel]
          unfold gap at g
          omega
      · omega
      · intro r' hr' hf
        rcases hf with h1 | ⟨h1, h2⟩
        · omega
        · have e1 := ih r'
          have e2 := ih (r' - 1)
          have n1 : ¬ (1 ≤ r' ∧ r' ≤ i) := by omega
          have n2 : ¬ (1 ≤ r' - 1 ∧ r' - 1 ≤ i) := by omega
          rw [if_neg n1] at e1
          rw [if_neg n2] at e2
          have s := hr.small (r' - 1) (by omega)
          have e3 : r' - 1 + 1 = r' := by omega
          rw [e3] at s
          omega
    refine ⟨fun r => ?_, fun _ => key⟩
    show width (t + i + 1) r = _
    rw [width_succ, key, ih r]
    by_cases h1 : r = i + 1
    · subst h1
      have n1 : ¬ (1 ≤ i + 1 ∧ i + 1 ≤ i) := by omega
      have n2 : (1 ≤ i + 1 ∧ i + 1 ≤ i + 1) := by omega
      rw [if_pos rfl, if_neg n1, if_pos n2]
      omega
    · rw [if_neg h1]
      by_cases h2 : 1 ≤ r ∧ r ≤ i
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

/-- The effect of one pass of length `p` on the free lengths: they act as countdown timers. -/
theorem pass_gaps {t p} (hr : Ready t) (hp : Stop t p) (q : Nat) (hq : 1 ≤ q) :
    gap (t + p) q = if q < p then gap t q - 1 else if q = p then t + p else gap t q := by
  have e := (pass_widths hr hp p (Nat.le_refl _)).1
  have e1 := e q
  have e2 := e (q + 1)
  have d := hr.desc q hq
  have z := hp.zero
  unfold gap at *
  by_cases h1 : q < p
  · rw [if_pos h1]
    rw [if_pos (by omega)] at e1 e2
    omega
  · rw [if_neg h1]
    by_cases h2 : q = p
    · subst h2
      rw [if_pos rfl]
      rw [if_pos (by omega)] at e1
      rw [if_neg (by omega)] at e2
      omega
    · rw [if_neg h2]
      rw [if_neg (by omega)] at e1 e2
      omega

theorem pass_ready {t p} (hr : Ready t) (hp : Stop t p) : Ready (t + p) := by
  have e := (pass_widths hr hp p (Nat.le_refl _)).1
  have z := hp.zero
  have hpos := hp.pos
  unfold gap at z
  constructor
  · intro r h
    have e1 := e r
    have e2 := e (r + 1)
    have d := hr.desc r h
    by_cases h1 : r < p
    · have g := hp.first r h h1
      unfold gap at g
      rw [if_pos (by omega)] at e1 e2
      omega
    · rw [if_neg (by omega)] at e2
      split at e1 <;> omega
  · intro r h
    have e1 := e r
    have e2 := e (r + 1)
    have s := hr.small r h
    by_cases h1 : r < p
    · rw [if_pos (by omega)] at e1 e2
      omega
    · rw [if_neg (by omega)] at e2
      by_cases h2 : r = p
      · subst h2
        rw [if_pos (by omega)] at e1
        omega
      · rw [if_neg (by omega)] at e1
        omega

/-! ## The sequence of passes -/

def lz (f : Nat → Nat) : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => if f s = 0 then s else lz f k (s + 1)

theorem lz_spec (f : Nat → Nat) : ∀ k s, f (s + k) = 0 →
    f (lz f k s) = 0 ∧ s ≤ lz f k s ∧ ∀ q, s ≤ q → q < lz f k s → 0 < f q
  | 0, s, h => by
    refine ⟨h, Nat.le_refl _, fun q h1 h2 => ?_⟩
    simp only [lz] at h2
    omega
  | k + 1, s, h => by
    unfold lz
    split
    · rename_i h0
      exact ⟨h0, Nat.le_refl _, fun q h1 h2 => by omega⟩
    · rename_i h0
      have h' : f (s + 1 + k) = 0 := by
        have : s + 1 + k = s + (k + 1) := by omega
        rw [this]; exact h
      obtain ⟨a, b, c⟩ := lz_spec f k (s + 1) h'
      refine ⟨a, by omega, fun q h1 h2 => ?_⟩
      by_cases hq : q = s
      · subst hq; omega
      · exact c q (by omega) h2

/-- Length of the pass that starts after brick `t`. -/
def plen (t : Nat) : Nat := lz (gap t) t 1

theorem plen_stop (t : Nat) : Stop t (plen t) := by
  have h : gap t (1 + t) = 0 := by
    unfold gap
    rw [width_zero_of_lt t (1 + t) (by omega)]
    omega
  obtain ⟨a, b, c⟩ := lz_spec (gap t) t 1 h
  exact ⟨b, a, c⟩

/-- Number of bricks on the wall when pass `j` starts. -/
def start : Nat → Nat
  | 0 => 0
  | j + 1 => start j + plen (start j)

theorem start_ready : ∀ j, Ready (start j)
  | 0 => ⟨fun _ _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
  | j + 1 => pass_ready (start_ready j) (plen_stop _)

theorem start_lt (j : Nat) : start j < start (j + 1) := by
  have := (plen_stop (start j)).pos
  show start j < start j + plen (start j)
  omega

theorem start_mono {i j : Nat} (h : i ≤ j) : start i ≤ start j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (start_lt _))

theorem le_start : ∀ j, j ≤ start j
  | 0 => Nat.zero_le _
  | j + 1 => by
    have := le_start j
    have := start_lt j
    omega

/-- Each brick is in exactly one pass. -/
theorem exists_pass (b : Nat) (hb : 1 ≤ b) :
    ∃ j i, 1 ≤ i ∧ i ≤ plen (start j) ∧ b = start j + i := by
  have : ∀ j, b ≤ start j → ∃ j i, 1 ≤ i ∧ i ≤ plen (start j) ∧ b = start j + i := by
    intro j
    induction j with
    | zero => intro h; simp [start] at h; omega
    | succ j ih =>
      intro h
      by_cases h1 : b ≤ start j
      · exact ih h1
      · refine ⟨j, b - start j, by omega, ?_, by omega⟩
        have : start (j + 1) = start j + plen (start j) := rfl
        omega
  exact this b (le_start b)

theorem width_desc_zero {t r : Nat} (hr : Ready t) (h1 : 1 ≤ r) (h : width t r = 0) :
    ∀ k, width t (r + k) = 0
  | 0 => h
  | k + 1 => by
    have a := width_desc_zero hr h1 h k
    have b := hr.desc (r + k) (by omega)
    show width t (r + k + 1) = 0
    omega

/-- The leftmost brick of row `n` is the last brick of a pass of length `n`. -/
theorem leftmost_pass {n b : Nat} (h : Leftmost n b) :
    ∃ j, plen (start j) = n ∧ b = start (j + 1) ∧ width (start j) n = 0 := by
  obtain ⟨hb, hrow, hw⟩ := h
  obtain ⟨j, i, h1, h2, h3⟩ := exists_pass b hb
  have hr := start_ready j
  have hs := plen_stop (start j)
  have e := pass_widths hr hs i h2
  have hi : i = n := by
    have := e.2 h1
    rw [← h3] at this
    omega
  subst hi
  have w0 : width (start j) i = 0 := by
    have := width_mono (t := start j) (t' := b - 1) i (by omega)
    omega
  have g0 : gap (start j) i = 0 := by unfold gap; omega
  have hp : plen (start j) = i := by
    by_cases hlt : i < plen (start j)
    · have := hs.first i h1 hlt
      omega
    · omega
  refine ⟨j, hp, ?_, w0⟩
  show b = start j + plen (start j)
  omega

/-! ## Bookkeeping for the set of timers that fired -/

def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + (k + 1)

theorem two_tri : ∀ k, 2 * tri k = k * (k + 1)
  | 0 => rfl
  | k + 1 => by
    have ih := two_tri k
    have : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
      rw [Nat.mul_comm (k + 1) (k + 1 + 1), ← Nat.add_mul, Nat.mul_comm]
    simp only [tri]
    omega

/-- Sum of the `p` in `1, ..., k` that did not fire. -/
def rest (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => rest g k + if g (k + 1) then 0 else k + 1

/-- Number of the `p` in `1, ..., k` that fired. -/
def cnt (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => cnt g k + if g (k + 1) then 1 else 0

theorem cnt_le (g) : ∀ k, cnt g k ≤ k
  | 0 => Nat.le_refl _
  | k + 1 => by
    have := cnt_le g k
    simp only [cnt]
    split <;> omega

def fire (g : Nat → Bool) (p : Nat) : Nat → Bool := fun q => if q = p then true else g q

theorem fire_ne (g) {p q : Nat} (h : q ≠ p) : fire g p q = g q := by simp [fire, h]

theorem fire_self (g) (p : Nat) : fire g p p = true := by simp [fire]

theorem rest_fire_lt (g) (p : Nat) : ∀ k, k < p → rest (fire g p) k = rest g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [rest]
    rw [rest_fire_lt g p k (by omega), fire_ne g (by omega)]

theorem cnt_fire_lt (g) (p : Nat) : ∀ k, k < p → cnt (fire g p) k = cnt g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [cnt]
    rw [cnt_fire_lt g p k (by omega), fire_ne g (by omega)]

theorem rest_fire (g) (p : Nat) (hp : 1 ≤ p) (hg : g p = false) :
    ∀ k, p ≤ k → rest (fire g p) k + p = rest g k
  | 0, h => by omega
  | k + 1, h => by
    simp only [rest]
    by_cases h1 : p = k + 1
    · subst h1
      rw [rest_fire_lt g _ k (by omega), fire_self, hg]
      simp
    · have := rest_fire g p hp hg k (by omega)
      rw [fire_ne g (by omega)]
      omega

theorem cnt_fire (g) (p : Nat) (hp : 1 ≤ p) (hg : g p = false) :
    ∀ k, p ≤ k → cnt (fire g p) k = cnt g k + 1
  | 0, h => by omega
  | k + 1, h => by
    simp only [cnt]
    by_cases h1 : p = k + 1
    · subst h1
      rw [cnt_fire_lt g _ k (by omega), fire_self, hg]
      simp
    · have := cnt_fire g p hp hg k (by omega)
      rw [fire_ne g (by omega)]
      omega

theorem rest_none : ∀ k, rest (fun _ => false) k = tri k
  | 0 => rfl
  | k + 1 => by simp [rest, tri, rest_none k]

theorem cnt_none : ∀ k, cnt (fun _ => false) k = 0
  | 0 => rfl
  | k + 1 => by simp [cnt, cnt_none k]

theorem rest_all (g) : ∀ k, (∀ p, 1 ≤ p → p ≤ k → g p = true) → rest g k = 0
  | 0, _ => rfl
  | k + 1, h => by
    simp only [rest]
    rw [rest_all g k (fun p h1 h2 => h p h1 (by omega)), h (k + 1) (by omega) (by omega)]
    simp

/-! ## The invariant of the phase between row `m` and row `n = a(m)` -/

/-- State of the wall after `T` bricks, in the phase that starts with brick `n`, the leftmost
    brick of row `m`. There are `m + x` rows, and `g` tells which old timers fired. -/
structure Phase (m n T x : Nat) (g : Nat → Bool) : Prop where
  time : n ≤ T
  room : m + x + 1 ≤ n
  empty : ∀ r, m + x < r → width T r = 0
  waiting : ∀ p, 1 ≤ p → p < m → g p = false → gap T p + x + m + 1 ≤ n
  fired : ∀ p, 1 ≤ p → p < m → g p = true → n ≤ gap T p + x + cnt g (m - 1)
  recent : ∀ p, m ≤ p → p ≤ m + x → n ≤ gap T p + x + cnt g (m - 1)
  total : T + rest g (m - 1) + m = n + tri (m + x)

theorem tri_pred (m : Nat) (h : 1 ≤ m) : tri (m - 1) + m = tri m := by
  cases m with
  | zero => omega
  | succ k => simp [tri]

theorem phase_init {m t : Nat} (hm : 1 ≤ m) (hr : Ready t) (hs : Stop t m)
    (hw : width t m = 0) (hroom : m + 1 ≤ t + m) :
    Phase m (t + m) (t + m) 0 (fun _ => false) := by
  have e := (pass_widths hr hs m (Nat.le_refl _)).1
  refine ⟨Nat.le_refl _, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro r h
    have := e r
    rw [if_neg (by omega)] at this
    have z := width_desc_zero hr hm hw (r - m)
    have : m + (r - m) = r := by omega
    rw [this] at z
    omega
  · intro p h1 h2 _
    have := pass_gaps hr hs p h1
    rw [if_pos h2] at this
    have a := hs.first p h1 h2
    have b := hr.small p h1
    unfold gap at *
    omega
  · intro p _ _ h; simp at h
  · intro p h1 h2
    have hp : p = m := by omega
    subst hp
    have := pass_gaps hr hs p hm
    rw [if_neg (by omega), if_pos rfl] at this
    omega
  · rw [rest_none]
    have := tri_pred m hm
    simp only [Nat.add_zero]
    omega

/-- One pass keeps the invariant, if it does not create row `n`. -/
theorem phase_step {m n T x g} (hm : 1 ≤ m) (h : Phase m n T x g) (hr : Ready T)
    {p : Nat} (hs : Stop T p) (hn : width (T + p) n = 0) :
    ∃ x' g', Phase m n (T + p) x' g' := by
  have e := (pass_widths hr hs p (Nat.le_refl _)).1
  have hc := cnt_le g (m - 1)
  have hroom := h.room
  have hpos := hs.pos
  have htime := h.time
  -- the pass is at most one row higher than the wall
  have hple : p ≤ m + x + 1 := by
    by_cases hlt : m + x + 1 < p
    · have := hs.first (m + x + 1) (by omega) hlt
      have := h.empty (m + x + 1) (by omega)
      unfold gap at *
      omega
    · omega
  have pgap := fun q hq => pass_gaps hr hs q hq
  by_cases h1 : p = m + x + 1
  · -- a new row
    have hne : p ≠ n := by
      intro hpn
      have := e p
      rw [if_pos (by omega)] at this
      rw [← hpn] at hn
      omega
    refine ⟨x + 1, g, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hlt
      have a := e r
      rw [if_neg (by omega)] at a
      have b := h.empty r (by omega)
      omega
    · intro q a b c
      have u := h.waiting q a b c
      have v := hs.first q a (by omega)
      rw [pgap q a, if_pos (by omega)]
      omega
    · intro q a b c
      have u := h.fired q a b c
      rw [pgap q a, if_pos (by omega)]
      omega
    · intro q a b
      by_cases hq : q = p
      · rw [pgap q (by omega), if_neg (by omega), if_pos hq]
        omega
      · have u := h.recent q a (by omega)
        rw [pgap q (by omega), if_pos (by omega)]
        omega
    · have u := h.total
      have : tri (m + (x + 1)) = tri (m + x) + (m + x + 1) := rfl
      omega
  · by_cases h2 : m ≤ p
    · -- impossible: this timer is still positive
      have u := h.recent p h2 (by omega)
      have z := hs.zero
      omega
    · -- an old timer fires
      have hgp : g p = false := by
        cases hg : g p with
        | false => rfl
        | true =>
          have u := h.fired p hpos (by omega) hg
          have z := hs.zero
          omega
      have c1 := cnt_fire g p hpos hgp (m - 1) (by omega)
      have r1 := rest_fire g p hpos hgp (m - 1) (by omega)
      refine ⟨x, fire g p, by omega, hroom, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hlt
        have a := e r
        rw [if_neg (by omega)] at a
        have b := h.empty r hlt
        omega
      · intro q a b c
        have hq : q ≠ p := by
          intro hqp
          rw [hqp, fire_self] at c
          exact absurd c (by simp)
        rw [fire_ne g hq] at c
        have u := h.waiting q a b c
        rw [pgap q a]
        by_cases hlt : q < p
        · rw [if_pos hlt]; omega
        · rw [if_neg hlt, if_neg hq]; exact u
      · intro q a b c
        rw [pgap q a]
        by_cases hq : q = p
        · rw [if_neg (by omega), if_pos hq]; omega
        · rw [fire_ne g hq] at c
          have u := h.fired q a b c
          by_cases hlt : q < p
          · rw [if_pos hlt]; omega
          · rw [if_neg hlt, if_neg hq]; omega
      · intro q a b
        have u := h.recent q a b
        rw [pgap q (by omega), if_neg (by omega), if_neg (by omega)]
        omega
      · have u := h.total
        omega

/-- When row `n` is created, all old timers fired exactly one time. -/
theorem phase_end {m n T x g} (hm : 1 ≤ m) (h : Phase m n T x g) (hs : Stop T n) :
    T + n + m = n + tri n := by
  have hroom := h.room
  have hx : m + x + 1 = n := by
    by_cases hlt : m + x + 1 < n
    · have := hs.first (m + x + 1) (by omega) hlt
      have := h.empty (m + x + 1) (by omega)
      unfold gap at *
      omega
    · omega
  have hall : rest g (m - 1) = 0 := by
    apply rest_all
    intro p h1 h2
    cases hg : g p with
    | true => rfl
    | false =>
      have u := h.waiting p h1 (by omega) hg
      have v := hs.first p h1 (by omega)
      omega
  have u := h.total
  rw [← hx]
  have : tri (m + x + 1) = tri (m + x) + (m + x + 1) := rfl
  omega

/-! ## Main theorem -/

theorem phase_exists {m j0 : Nat} (hm : 1 ≤ m) (hlen : plen (start j0) = m)
    (hw : width (start j0) m = 0) (hroom : m + 1 ≤ start (j0 + 1)) :
    ∀ k, width (start (j0 + 1 + k)) (start (j0 + 1)) = 0 →
      ∃ x g, Phase m (start (j0 + 1)) (start (j0 + 1 + k)) x g
  | 0, _ => by
    have hs := plen_stop (start j0)
    rw [hlen] at hs
    have e : start (j0 + 1) = start j0 + m := by
      show start j0 + plen (start j0) = _
      rw [hlen]
    refine ⟨0, fun _ => false, ?_⟩
    show Phase m (start (j0 + 1)) (start (j0 + 1)) 0 _
    rw [e] at hroom ⊢
    exact phase_init hm (start_ready j0) hs hw hroom
  | k + 1, h => by
    have hm1 : width (start (j0 + 1 + k)) (start (j0 + 1)) = 0 := by
      have := width_mono (t := start (j0 + 1 + k)) (t' := start (j0 + 1 + (k + 1)))
        (start (j0 + 1)) (start_mono (by omega))
      omega
    obtain ⟨x, g, hP⟩ := phase_exists hm hlen hw hroom k hm1
    exact phase_step hm hP (start_ready _) (plen_stop _) h

theorem tri_formula (n L m : Nat) (h : L + m = n + tri n) : 2 * (L + m) = n * (n + 3) := by
  have := two_tri n
  have e : n * (n + 3) = n * (n + 1) + n * 2 := by rw [← Nat.mul_add]
  omega

/-- **Udovenko's conjecture** (OEIS A395531): if the leftmost brick of row `m` has length `n`,
    and the leftmost brick of row `n` has length `L`, then `L = n(n+3)/2 - m`. -/
theorem udovenko {m n L : Nat} (hm : 1 ≤ m) (h1 : Leftmost m n) (h2 : Leftmost n L) :
    2 * (L + m) = n * (n + 3) := by
  apply tri_formula
  obtain ⟨j0, hl0, hn, hw0⟩ := leftmost_pass h1
  obtain ⟨j1, hl1, hL, hw1⟩ := leftmost_pass h2
  have hLn : L = start j1 + n := by
    rw [hL]; show start j1 + plen (start j1) = _; rw [hl1]
  have hnm : n = start j0 + m := by
    rw [hn]; show start j0 + plen (start j0) = _; rw [hl0]
  by_cases hone : start j0 = 0
  · -- first pass: m = n = L = 1
    have hm1 : m = 1 := by
      have a := plen_stop (start j0)
      rw [hl0] at a
      by_cases hlt : 1 < m
      · have b := a.first 1 (by omega) hlt
        rw [hone] at b
        simp [gap, width] at b
      · omega
    have hn1 : n = 1 := by omega
    subst hn1
    have hj1 : start j1 = 0 := by
      cases j1 with
      | zero => rfl
      | succ k =>
        -- after the first pass, row 1 is not empty
        exfalso
        have a := plen_stop (start 0)
        have p1 : plen (start 0) = 1 := by
          have c := a.pos
          by_cases hlt : 1 < plen (start 0)
          · have b := a.first 1 (by omega) hlt
            simp [gap, width, start] at b
          · omega
        have e := (pass_widths (start_ready 0) a _ (Nat.le_refl _)).1 1
        rw [if_pos (by omega)] at e
        have mono := width_mono (t := start 1) (t' := start (k + 1)) 1 (start_mono (by omega))
        have : start 1 = start 0 + plen (start 0) := rfl
        rw [this] at mono
        omega
    subst hm1
    rw [hLn, hj1]
    rfl
  · -- general case
    have hroom : m + 1 ≤ start (j0 + 1) := by omega
    have hj : j0 + 1 ≤ j1 := by
      by_cases hlt : j1 < j0
      · exfalso
        have : start (j1 + 1) ≤ start j0 := start_mono (by omega)
        omega
      · by_cases heq : j1 = j0
        · exfalso
          rw [heq, hl0] at hl1
          omega
        · omega
    have e : j0 + 1 + (j1 - (j0 + 1)) = j1 := by omega
    obtain ⟨x, g, hP⟩ := phase_exists hm hl0 hw0 hroom (j1 - (j0 + 1))
      (by rw [e, ← hn]; exact hw1)
    rw [e, ← hn] at hP
    have hs := plen_stop (start j1)
    rw [hl1] at hs
    have := phase_end hm hP hs
    omega

/-! ## Each row gets a leftmost brick, and only one -/

theorem long_pass_after {p j : Nat} (hp : 1 ≤ p) (hg : 0 < gap (start j) p) :
    ∀ k, 0 < gap (start (j + k)) p ∨ ∃ i, i < k ∧ p < plen (start (j + i))
  | 0 => Or.inl hg
  | k + 1 => by
    rcases long_pass_after hp hg k with h | ⟨i, hi, h⟩
    · by_cases hl : p < plen (start (j + k))
      · exact Or.inr ⟨k, by omega, hl⟩
      · left
        show 0 < gap (start (j + k) + plen (start (j + k))) p
        rw [pass_gaps (start_ready _) (plen_stop _) p hp, if_neg hl]
        split
        · have := (plen_stop (start (j + k))).pos
          omega
        · exact h
    · exact Or.inr ⟨i, by omega, h⟩

/-- Passes of length at least `p` never stop. -/
theorem long_passes : ∀ p j, ∃ i, j ≤ i ∧ p ≤ plen (start i)
  | 0, j => ⟨j, Nat.le_refl _, Nat.zero_le _⟩
  | p + 1, j => by
    obtain ⟨i, hi, h⟩ := long_passes p j
    by_cases h0 : p = 0
    · refine ⟨j, Nat.le_refl _, ?_⟩
      have := (plen_stop (start j)).pos
      omega
    by_cases h1 : p < plen (start i)
    · exact ⟨i, hi, h1⟩
    · have h2 : plen (start i) = p := by omega
      have hg : 0 < gap (start (i + 1)) p := by
        show 0 < gap (start i + plen (start i)) p
        rw [pass_gaps (start_ready _) (plen_stop _) p (by omega), if_neg (by omega),
          if_pos h2.symm]
        omega
      obtain ⟨i', hi', h'⟩ := long_passes p (i + 1)
      rcases long_pass_after (by omega) hg (i' - (i + 1)) with h3 | ⟨u, _, h3⟩
      · have e : i + 1 + (i' - (i + 1)) = i' := by omega
        rw [e] at h3
        refine ⟨i', by omega, ?_⟩
        have z := (plen_stop (start i')).zero
        by_cases h4 : plen (start i') = p
        · rw [h4] at z; omega
        · omega
      · exact ⟨i + 1 + u, by omega, h3⟩

theorem exists_leftmost (n : Nat) (hn : 1 ≤ n) : ∃ b, Leftmost n b := by
  obtain ⟨i, _, h⟩ := long_passes n 0
  have e := (pass_widths (start_ready i) (plen_stop _) _ (Nat.le_refl _)).1 n
  rw [if_pos ⟨hn, h⟩] at e
  have : ∀ t, 0 < width t n → ∃ b, Leftmost n b := by
    intro t
    induction t with
    | zero => intro h; simp [width] at h
    | succ t ih =>
      intro h
      by_cases h0 : 0 < width t n
      · exact ih h0
      · refine ⟨t + 1, by omega, ?_, by simp only [Nat.add_sub_cancel]; omega⟩
        rw [width_succ] at h
        split at h
        · rename_i h1; exact h1.symm
        · omega
  exact this _ (by rw [e]; omega)

theorem leftmost_unique {n b b' : Nat} (h : Leftmost n b) (h' : Leftmost n b') : b = b' := by
  have aux : ∀ {b b'}, Leftmost n b → Leftmost n b' → ¬ b < b' := by
    intro b b' h h' hlt
    obtain ⟨h1, h2, _⟩ := h
    obtain ⟨_, _, h3⟩ := h'
    have e : width b n = width (b - 1) n + b := by
      have hb : b - 1 + 1 = b := by omega
      have := width_succ (b - 1) n
      rw [hb] at this
      rw [this, if_pos h2.symm]
    have := width_mono (t := b) (t' := b' - 1) n (by omega)
    omega
  have := aux h h'
  have := aux h' h
  omega

/-- Final form. The sequence `a` exists, it is unique, and `a(a(m)) = a(m)(a(m)+3)/2 - m`. -/
theorem main : ∃ a : Nat → Nat,
    (∀ n, 1 ≤ n → Leftmost n (a n)) ∧
    (∀ n b, 1 ≤ n → Leftmost n b → b = a n) ∧
    (∀ m, 1 ≤ m → a (a m) = a m * (a m + 3) / 2 - m) := by
  refine ⟨fun n => if h : 1 ≤ n then Classical.choose (exists_leftmost n h) else 0, ?_, ?_, ?_⟩
  · intro n hn
    simp only [hn, dite_true]
    exact Classical.choose_spec (exists_leftmost n hn)
  · intro n b hn hb
    simp only [hn, dite_true]
    exact leftmost_unique hb (Classical.choose_spec (exists_leftmost n hn))
  · intro m hm
    have h1 := Classical.choose_spec (exists_leftmost m hm)
    simp only [hm, dite_true]
    have hn : 1 ≤ Classical.choose (exists_leftmost m hm) := h1.1
    simp only [hn, dite_true]
    have h2 := Classical.choose_spec (exists_leftmost _ hn)
    have := udovenko hm h1 h2
    omega

end Bricks

-- A direct test of the definitions: the rows of bricks 1 to 8, and the width of row 1.
#eval (List.range 8).map fun t => Bricks.row (t + 1)   -- expected: 1 1 2 1 1 2 3 1
#eval Bricks.width 8 1                                  -- expected: 1+2+4+5+8 = 20

#print axioms Bricks.udovenko
#print axioms Bricks.main
