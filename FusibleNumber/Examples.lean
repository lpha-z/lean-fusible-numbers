module
public import FusibleNumber

/-!
# Small values of the fusible gap function

Given two consecutive fusible numbers `a < b`, fusing each with a suitable
`u` produces another consecutive pair. Indeed, `conj_7_1` sends any point
strictly between the new endpoints back to a fusible number in `(a, b)`.

For the examples through `5/2`, we search with a depth bound. The result
is always a consecutive pair, and each example checks that the pair starts
at the requested input. For `11/4`, we prove a formula for repeated fusions
and use the kernel to check where the formula applies.
-/

namespace FusibleNumber

/-- Distance to the next fusible number. The default is irrelevant whenever
we exhibit a least positive difference. -/
@[expose] public noncomputable def m (x : ℚ) : ℚ := by
  classical
  exact if h : ∃ d, IsLeast {t : ℚ | 0 < t ∧ IsFusible (x + t)} d then h.choose else 0

private def Consecutive (p : ℚ × ℚ) : Prop :=
  IsFusible p.1 ∧ IsFusible p.2 ∧ p.1 < p.2 ∧ ∀ z, IsFusible z → z ∉ Set.Ioo p.1 p.2

private theorem zero_or_half {q : ℚ} (h : IsFusible q) : q = 0 ∨ 1 / 2 ≤ q := by
  induction h with
  | zero => exact Or.inl rfl
  | fuse _ _ _ _ _ ia ib =>
    right
    rcases ia with h | h <;> rcases ib with g | g <;> linarith

private def ε (i : ℕ) : ℚ := 1 / 2 ^ i

private theorem ε_succ (i : ℕ) : ε (i + 1) = ε i / 2 := by
  rw [ε, ε, pow_succ, div_div]

private theorem ε_pos (i : ℕ) : 0 < ε i := by unfold ε; positivity

private theorem ε_anti {i j : ℕ} (le : i ≤ j) : ε j ≤ ε i :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) le)

/-- Below one, start at zero and repeatedly fuse with zero. -/
private def belowOne (k : ℕ) : ℚ × ℚ := (1 - ε k, 1 - ε (k + 1))

private theorem belowOne_spec (k : ℕ) : Consecutive (belowOne k) := by
  induction k with
  | zero =>
    norm_num [Consecutive, belowOne, ε]
    exact ⟨.zero, isFusible_one_half, fun q h lo => by rcases zero_or_half h with a | a <;> linarith⟩
  | succ k ih =>
    obtain ⟨_, fy, _, none⟩ := ih
    simp only [belowOne, Consecutive] at *
    have hp := ε_pos (k + 1)
    have hy : 0 ≤ 1 - ε (k + 1) := by rcases zero_or_half fy with h | h <;> linarith
    rw [ε_succ (k + 1)]
    refine ⟨fy, ?_, by linarith, ?_⟩
    · rw [show 1 - ε (k + 1) / 2 = (0 + (1 - ε (k + 1)) + 1) / 2 by ring]
      exact .fuse _ _ .zero fy (by rw [abs_lt]; constructor <;> linarith)
    intro q hq h
    rw [Set.mem_Ioo] at h
    have eq := ε_succ k
    cases hq with
    | zero => linarith
    | fuse a b fa fb _ =>
      rcases zero_or_half fa with ha | ha
      · exact none b fb ⟨by linarith, by linarith⟩
      rcases zero_or_half fb with hb | hb
      · exact none a fa ⟨by linarith, by linarith⟩
      linarith

/-- Try to lift `ab` to the interval with index `n` in Conjecture 7.1
for `xy`. We also need a witness that the fixed operand `u` is fusible.
A failed check simply returns the previously certified pair `xy`. -/
private def liftPair (xy ab uv : ℚ × ℚ) (n : ℕ) : ℚ × ℚ :=
  let (x, y) := xy
  let (a, b) := ab
  let u := x + (2 - 1 / 2 ^ n) * (y - x)
  let l := (u + a + 1) / 2
  let r := (u + b + 1) / 2
  if (u = y ∨ u = uv.1) ∧ |u - a| < 1 ∧ |u - b| < 1 ∧
      y + 1 - (y - x) / 2 ^ n ≤ l ∧ r ≤ y + 1 - (y - x) / 2 ^ (n + 1) then
    (l, r)
  else
    xy

private theorem liftPair_spec {xy ab uv : ℚ × ℚ} (n : ℕ)
    (hxy : Consecutive xy) (hab : Consecutive ab) (huv : Consecutive uv) :
    Consecutive (liftPair xy ab uv n) := by
  rcases xy with ⟨x, y⟩
  rcases ab with ⟨a, b⟩
  rcases hxy with ⟨fx, fy, lt, none⟩
  rcases hab with ⟨fa, fb, lt', none'⟩
  dsimp only at *
  unfold liftPair
  dsimp only
  split
  · rename_i ok
    obtain ⟨hu, ha, hb, lo, hi⟩ := ok
    have fu : IsFusible (x + (2 - 1 / 2 ^ n) * (y - x)) :=
      hu.elim (fun h => h.symm ▸ fy) (fun h => h.symm ▸ huv.1)
    refine ⟨.fuse _ _ fu fa ha, .fuse _ _ fu fb hb, by dsimp; linarith, ?_⟩
    intro q hq h
    rw [Set.mem_Ioo] at h
    dsimp only at h
    have f := conj_7_1 x y q n fx fy lt none hq ⟨lo.trans h.1.le, h.2.trans_le hi⟩
    exact none' _ f ⟨by linarith, by linarith⟩
  · exact ⟨fx, fy, lt, none⟩

private def row (ratio : ℚ) : ℕ :=
  (ratio.num.toNat / ratio.den).log2

/-- Try to locate the pair containing `q`. The index estimates are only
search hints, since `liftPair` checks the interval bounds explicitly. -/
private def bracket : ℕ → ℚ → ℚ × ℚ
  | 0, _ => belowOne 0
  | d + 1, q =>
    if q < 1 then belowOne (row (1 / (1 - q))) else
      let xy := bracket d (q - 1)
      let (x, y) := xy
      let n := row ((y - x) / (y - q + 1))
      let u := x + (2 - 1 / 2 ^ n) * (y - x)
      liftPair xy (bracket d (2 * q - 1 - u)) (bracket d u) n

private theorem bracket_spec (d : ℕ) (q : ℚ) : Consecutive (bracket d q) := by
  induction d generalizing q with
  | zero => exact belowOne_spec 0
  | succ d ih =>
    rw [bracket]
    split
    · exact belowOne_spec _
    · dsimp only
      exact liftPair_spec _ (ih _) (ih _) (ih _)

private theorem gap_of_consecutive (x δ : ℚ) (h : Consecutive (x, x + δ)) : m x = δ := by
  obtain ⟨_, fy, lt, none⟩ := h
  dsimp only at *
  have least : IsLeast {t : ℚ | 0 < t ∧ IsFusible (x + t)} δ := by
    refine ⟨⟨by linarith, fy⟩, ?_⟩
    rintro t ⟨ht, ft⟩
    exact le_of_not_gt fun hi => none (x + t) ft ⟨by linarith, by linarith⟩
  unfold m
  rw [dif_pos ⟨δ, least⟩]
  exact IsLeast.unique (Classical.choose_spec _) least

private theorem gap (x δ : ℚ) (d : ℕ) (eq : bracket d x = (x, x + δ)) :
    m x = δ := gap_of_consecutive x δ (eq ▸ bracket_spec d x)

example : m 0 = 1 / 2 := gap _ _ 1 (by decide +kernel)
example : m (1 / 2) = 1 / 2 ^ 2 := gap _ _ 1 (by decide +kernel)
example : m 1 = 1 / 2 ^ 3 := gap _ _ 4 (by decide +kernel)
example : m (3 / 2) = 1 / 2 ^ 5 := gap _ _ 6 (by decide +kernel)
example : m (7 / 4) = 1 / 2 ^ 7 := gap _ _ 8 (by decide +kernel)
example : m 2 = 1 / 2 ^ 10 := gap _ _ 11 (by decide +kernel)
example : m (17 / 8) = 1 / 2 ^ 13 := gap _ _ 14 (by decide +kernel)
example : m (9 / 4) = 1 / 2 ^ 17 := gap _ _ 18 (by decide +kernel)
example : m (5 / 2) = 1 / 2 ^ 51 := gap _ _ 52 (by decide +kernel)

/-! ## The gap at `11/4`

For `11/4` we group successive fusions with the same fixed operand.
The gap is halved at each fusion, so we only need to count them.
-/

private def HasGap (x : ℚ) (e : ℕ) : Prop := Consecutive (x, x + ε e)

/-- A sequence of consecutive pairs approaching `c` from below. -/
private def Row (c : ℚ) (p : ℕ) : Prop := ∀ i ≥ p, HasGap (c - ε i) (i + 1)

private theorem firstRow : Row 1 0 := by
  intro i _
  unfold HasGap
  rw [show 1 - ε i + ε (i + 1) = 1 - ε (i + 1) by linarith [ε_succ i]]
  exact belowOne_spec i

/-- In the interval starting at `c - ε p + 1`, choose the fixed input
`c - ε k` and lift the pair starting at `a`. -/
private theorem Row.lift {c a : ℚ} {p k e : ℕ} (r : Row c p) (lt : p < k)
    (h : HasGap a e) (lo : c - ε p + 1 - ε k ≤ a) (hi : a + ε e ≤ c - ε p + 1) :
    HasGap ((c - ε k + a + 1) / 2) (e + 1) := by
  let n := k - (p + 1)
  have eq : ε (p + 1) / 2 ^ n = ε k := by
    rw [ε, div_div, ← pow_add, show p + 1 + n = k by omega]
    rfl
  have h' := liftPair_spec n (r p le_rfl) h (r k lt.le)
  simp only [liftPair, add_sub_cancel_left, eq, pow_succ, ← div_div] at h'
  have fix : c - ε p + (2 - 1 / 2 ^ n) * ε (p + 1) = c - ε k := by
    rw [← eq, ε_succ]; ring
  rw [fix, if_pos] at h'
  · unfold HasGap
    rw [ε_succ, show (c - ε k + a + 1) / 2 + ε e / 2 = (c - ε k + (a + ε e) + 1) / 2 by ring]
    exact h'
  · have hp : ε p ≤ 1 := (ε_anti (Nat.zero_le p)).trans_eq (by norm_num [ε])
    have hk := ε_anti lt
    have he := ε_pos e
    have hd := ε_pos p
    refine ⟨Or.inr rfl, abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ε_succ p]

/-- At each step from index `p` to `k`, the point being lifted is exactly
`ε k` below the next interval boundary. We can keep fusing with `c - ε k`.
Each fusion increases the gap exponent by one. -/
private theorem Row.iterate {c : ℚ} {p k e : ℕ} (r : Row c p) (le : p ≤ k) (he : k ≤ e)
    (h : HasGap (c + 1 - ε p - ε k) e) : HasGap (c + 1 - 2 * ε k) (e + (k - p)) := by
  induction le using Nat.decreasingInduction generalizing e with
  | self => simpa only [Nat.sub_self, add_zero, two_mul, ← sub_sub] using h
  | of_succ p lt ih =>
    have step := r.lift lt h (by linarith) (by linarith [ε_anti he])
    rw [show e + (k - p) = e + 1 + (k - (p + 1)) by omega]
    apply ih (fun i hi => r i (by omega)) (by omega)
    convert step using 1
    linarith [ε_succ p]

/-- A family of rows whose limits themselves approach `c`. -/
private def Rows (c : ℚ) (a : ℕ) : Prop := ∀ j ≥ a, Row (c - ε (j + 1)) (j + 1)

/-- Lift pairs below one with the fixed inputs `1 - ε j`. -/
private theorem rowsThreeHalves : Rows (3 / 2) 1 := by
  rintro j hj (_ | i) hi
  · omega
  have h0 : ε 0 = 1 := by norm_num [ε]
  have h := firstRow.lift hj (firstRow i (by omega))
    (by linarith [ε_anti (show j ≤ i by omega)])
    (by linarith [ε_anti (Nat.le_succ i)])
  convert h using 1
  linarith [ε_succ j, ε_succ i]

/-- Lifting the preceding rows with `1 - ε (j + 2)` gives a new family
for each `j`, with limits approaching `7/4 - ε (j + 3)`. -/
private theorem rowsSevenFourths (j : ℕ) : Rows (7 / 4 - ε (j + 3)) (j + 3) := by
  rintro (_ | a) ha (_ | i) hi <;> try omega
  have row : Row 1 1 := fun k _ => firstRow k (by omega)
  have h1 : ε 1 = 1 / 2 := by norm_num [ε]
  have h := row.lift (k := j + 2) (by omega) (rowsThreeHalves a (by omega) i (by omega))
    (by linarith [ε_anti (show j + 2 ≤ a by omega), ε_anti (show a + 1 ≤ i by omega),
      ε_succ a])
    (by linarith [ε_anti (Nat.le_succ i), ε_pos (a + 1)])
  convert h using 1
  linarith [ε_succ (a + 1), ε_succ (j + 2), ε_succ i]

/-- Use `2t + 1, 2t - 1, …, 1` fusions on successive rows.
Their total contribution to the gap exponent is `(t + 1)²`. -/
private theorem HasGap.triangle {x c : ℚ} {a e : ℕ} (h : HasGap x e) (r : Rows c a) (t : ℕ)
    (ok : x = c + 1 - ε a - ε (a + 2 * t + 2) ∧ a + 2 * t + 2 ≤ e) :
    HasGap (c + 1 - ε (a + t)) (e + (t + 1) ^ 2) := by
  obtain ⟨rfl, he⟩ := ok
  have step := (r a le_rfl).iterate (by omega) he (by convert h using 1; linarith [ε_succ a])
  rw [show a + 2 * t + 2 - (a + 1) = 2 * t + 1 by omega, ε_succ (a + 2 * t + 1)] at step
  cases t with
  | zero =>
    convert step using 1
    · simp only [mul_zero, add_zero]; linarith [ε_succ a]
    · simp
  | succ t =>
    have next := HasGap.triangle step (a := a + 1) (c := c) (fun i hi => r i (by omega)) t
      ⟨by rw [show a + 2 * (t + 1) + 1 = a + 1 + 2 * t + 2 by omega]; ring, by omega⟩
    convert next using 1
    · rw [show a + t.succ = a + 1 + t by omega]
    · ring
termination_by t

/- To reach 11/4 we fuse the successor of 7/4 with 11/4 - ε 7.
Work backwards to choose the triangle sizes. For `rowsSevenFourths j` we go
  from 11/4 - ε (j + 2) - ε (j + 2*t + 5)
  to   11/4 - ε (j + 3) - ε (j + t + 3).
The last triangle has j = 5 and t = 0. Matching the endpoints gives
t = 2*t' + 3 for the triangle preceding one of size parameter t'.
This takes us back to 5/2 - ε 191. The triangle for `rowsThreeHalves`
therefore has t = 190 and starts at 2 - ε 383. -/
example : m (11 / 4) = 1 / 2 ^ 48804 := by
  have h := firstRow.iterate (k := 384) (e := 385) (by decide) (by decide)
    (by convert firstRow 384 (by decide) using 1; decide +kernel)
  have h := h.triangle rowsThreeHalves 190 (by decide +kernel)
  have h := h.triangle (rowsSevenFourths 0) 93 (by decide +kernel)
  have h := h.triangle (rowsSevenFourths 1) 45 (by decide +kernel)
  have h := h.triangle (rowsSevenFourths 2) 21 (by decide +kernel)
  have h := h.triangle (rowsSevenFourths 3) 9 (by decide +kernel)
  have h := h.triangle (rowsSevenFourths 4) 3 (by decide +kernel)
  have h := h.triangle (rowsSevenFourths 5) 0 (by decide +kernel)
  have xy := bracket_spec 8 (7 / 4)
  apply gap_of_consecutive
  convert liftPair_spec 0 xy h xy using 1
  decide +kernel

end FusibleNumber
