module
public import FusibleNumber

/-!
# Values of the fusible gap function

Given two consecutive fusible numbers `a < b`, fusing each with a suitable
`u` produces another consecutive pair. Indeed, `conj_7_1` sends any point
strictly between the new endpoints back to a fusible number in `(a, b)`.

For the examples through `5/2`, we search with a depth bound. The result
is always a consecutive pair, and each example checks that the pair starts
at the requested input. For `11/4` and `3`, we count
repeated fusions symbolically. A single recurrence gives the gap at every
`3 - 2^(-n)`. We evaluate it at `n = 2` and bound its growth at `n = 10`.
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

/-! ## Repeated fusions

Write `ε i = 2^(-i)`. Each fusion halves the gap, so we can track its
exponent by counting fusions. We first group runs with a fixed operand,
then nest such runs to compute the gaps at `3 - ε n` and at `3`.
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

/-- Nested families of rows, with all pairs in the interval `[c - ε p, c]`. -/
private def Rows : ℕ → ℚ → ℕ → Prop
  | 0, c, p => Row c p
  | n + 1, c, p => ∀ j > p, Rows n (c - ε j) j

/-- Lift every row in a family by fusing with the same fixed operand. -/
private theorem Rows.lift {n p k : ℕ} {c u : ℚ} (r : Rows n c p) (pk : p ≤ k)
    (f : ∀ {x : ℚ} {e : ℕ}, HasGap x e → c - ε k ≤ x → x + ε e ≤ c →
      HasGap ((u + x + 1) / 2) (e + 1)) :
    Rows n ((u + c + 1) / 2) (k + 1) := by
  induction n generalizing c p k with
  | zero =>
    rw [Rows] at r ⊢
    rintro (_ | i) hi
    · omega
    have h := f (r i (by omega)) (by linarith [ε_anti (show k ≤ i by omega)])
      (by linarith [ε_anti (Nat.le_succ i)])
    convert h using 1
    linarith [ε_succ i]
  | succ n ih =>
    rw [Rows] at r ⊢
    rintro (_ | j) hj
    · omega
    have le := ε_anti (show k + 1 ≤ j by omega)
    rw [show (u + c + 1) / 2 - ε (j + 1) = (u + (c - ε j) + 1) / 2 by linarith [ε_succ j]]
    apply ih (r j (by omega)) le_rfl
    exact fun h lo hi => f h (by linarith [ε_succ k]) (by linarith [ε_pos j])

private theorem anchorRows (n : ℕ) : Rows n (2 - ε n) n := by
  induction n with
  | zero => norm_num [Rows, ε]; exact firstRow
  | succ n ih =>
    rw [Rows]
    rintro (_ | k) hk
    · omega
    have row : Row 1 n := fun i _ => firstRow i (Nat.zero_le i)
    rw [show 2 - ε (n + 1) - ε (k + 1) = (1 - ε k + (2 - ε n) + 1) / 2 by
      linarith [ε_succ n, ε_succ k]]
    apply ih.lift (by omega)
    exact fun h lo hi => row.lift (by omega) h (by linarith) (by linarith)

private theorem Rows.first {n p : ℕ} {c : ℚ} (r : Rows n c p) :
    HasGap (c - ε p) (p + n + 1) := by
  induction n generalizing c p with
  | zero => rw [Rows] at r; exact r p le_rfl
  | succ n ih =>
    rw [Rows] at r
    convert ih (r (p + 1) (by omega)) using 1
    · linarith [ε_succ p]
    · omega

private theorem anchorGap (n : ℕ) : HasGap (2 - ε n) (2 * n + 3) := by
  convert (anchorRows (n + 1)).first using 1
  · linarith [ε_succ n]
  · omega

/-- A block at depth zero is a single run. At depth `n+1`, concatenate
`d+1` blocks at depth `n`, matching their endpoints from right to left.
`width` measures the distance between the two binary positions at the start. -/
private def width : ℕ → ℕ → ℕ
  | 0, d => d + 1
  | n + 1, d => (fun i => width n i + 1)^[d + 1] 0

/-- Parameters of the smaller blocks, read backwards from the last one. -/
private def span (n d : ℕ) : ℕ := (fun i => width n i + 1)^[d] 0

private theorem span_succ (n d : ℕ) : span n (d + 1) = width (n + 1) d := rfl

private theorem width_step (n d : ℕ) : width (n + 1) d = width n (span n d) + 1 :=
  Function.iterate_succ_apply' _ _ _

private theorem width_gt (n d : ℕ) : d < width n d := by
  induction n generalizing d with
  | zero => simp [width]
  | succ n ih =>
    induction d with
    | zero => rw [width_step]; omega
    | succ d hd =>
      rw [width_step, span_succ]
      have := ih (width (n + 1) d)
      omega

/-- Number of fusions in a block. At depth one the runs have lengths
`2d + 1, 2d - 1, …, 1`, so `steps 1 d = (d+1)²`. -/
private def steps : ℕ → ℕ → ℕ
  | 0, d => d + 1
  | n + 1, d => ∑ i ∈ Finset.range (d + 1), steps n (span n i)

/-- Transfer a gap through a whole block and count the halvings. -/
private theorem Rows.block {n a e : ℕ} {c : ℚ} (r : Rows n c a) (d : ℕ)
    (he : a + width n d ≤ e)
    (h : HasGap (c + 1 - ε a - ε (a + width n d)) e) :
    HasGap (c + 1 - ε (a + d)) (e + steps n d) := by
  cases n with
  | zero =>
    rw [Rows] at r
    simp only [width, steps] at he h ⊢
    convert r.iterate (by omega) he h using 1
    · rw [← Nat.add_assoc, ε_succ]; ring
    · omega
  | succ n =>
    rw [Rows] at r
    rw [width_step] at h he
    -- The first subblock uses the family with the smallest possible index.
    have step := Rows.block (r (a + 1) (by omega)) (span n d) (e := e) (by omega)
      (by rw [show a + 1 + width n (span n d) = a + (width n (span n d) + 1) by omega]
          convert h using 1; linarith [ε_succ a])
    cases d with
    | zero =>
      convert step using 1
      · simp only [span, Function.iterate_zero_apply, add_zero]; linarith [ε_succ a]
      · simp [steps, span]
    | succ d =>
      rw [span_succ] at he step
      have := width_gt n (width (n + 1) d)
      have tail := Rows.block (n := n + 1) (a := a + 1) (c := c)
        (by rw [Rows]; exact fun j hj => r j (by omega)) d
        (e := e + steps n (width (n + 1) d)) (by omega) (by convert step using 1; ring)
      convert tail using 1
      · rw [show a + d.succ = a + 1 + d by omega]
      · rw [steps, steps, Finset.sum_range_succ, span_succ]; omega
termination_by (n, d)
decreasing_by all_goals subst_vars; decreasing_tactic

/-! ## Gaps at and below three -/

/-- If `x` has gap `ε k`, fuse its successor with `x + 1 - ε k` to reach `x + 1`.
The gap at the latter input is halved, provided it is at most `ε k`. -/
private theorem HasGap.succ {x : ℚ} {k e : ℕ} (h : HasGap x k) (hk : 0 < k)
    (he : k ≤ e) (ha : HasGap (x + 1 - ε k) e) : HasGap (x + 1) (e + 1) := by
  have s := liftPair_spec 0 h ha h
  simp only [liftPair, add_sub_cancel_left, pow_zero, div_one, show (2 : ℚ) - 1 = 1 by norm_num,
    one_mul] at s
  rw [if_pos] at s
  · unfold HasGap
    convert s using 2 <;> linarith [ε_succ e]
  · have hp := ε_pos e
    have ht := ε_anti he
    have hs : ε k ≤ 1 / 2 := (ε_anti hk).trans_eq (by norm_num [ε])
    refine ⟨Or.inl trivial, abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Gap exponent at `3 - ε n - ε (n + d)`. The starting point of each block
at level `n + 1` is the endpoint of a block at level `n`. -/
private def exponent : ℕ → ℕ → ℕ
  | 0, d => 2 * d + 3
  | n + 1, d => exponent n (width (n + 1) d + 1) + steps (n + 1) d

private theorem exponent_ge (n d : ℕ) : n + d ≤ exponent n d := by
  induction n generalizing d with
  | zero => rw [exponent]; omega
  | succ n ih =>
    rw [exponent]
    have := ih (width (n + 1) d + 1)
    have := width_gt (n + 1) d
    omega

private theorem checkpoint (n d : ℕ) :
    HasGap (3 - ε n - ε (n + d)) (exponent n d) := by
  induction n generalizing d with
  | zero =>
    have h0 : ε 0 = 1 := by norm_num [ε]
    have h := firstRow.iterate (k := d + 1) (e := d + 2) (by omega) (by omega)
      (by convert firstRow (d + 1) (by omega) using 1; linarith)
    convert h using 1
    · rw [Nat.zero_add]; linarith [ε_succ d]
    · rw [exponent]; omega
  | succ n ih =>
    rw [exponent]
    have h := (anchorRows (n + 1)).block d (e := exponent n (width (n + 1) d + 1))
      (by have := exponent_ge n (width (n + 1) d + 1); omega)
      (by convert ih (width (n + 1) d + 1) using 1
          rw [show n + 1 + width (n + 1) d = n + (width (n + 1) d + 1) by omega]
          linarith [ε_succ n])
    convert h using 1
    ring

/-- The gap at `2 - ε n` is `ε (2*n + 3)`. Thus the final fusion starts
at the checkpoint with `n + d = 2*n + 3`. -/
private theorem gapBelowThree (n : ℕ) :
    HasGap (3 - ε n) (exponent n (n + 3) + 1) := by
  have h := (anchorGap n).succ (e := exponent n (n + 3)) (by omega)
    (by have := exponent_ge n (n + 3); omega)
    (by convert checkpoint n (n + 3) using 1; rw [show 2 * n + 3 = n + (n + 3) by omega]; ring)
  convert h using 1
  ring

example : m (11 / 4) = 1 / 2 ^ 48804 := by
  have h := gapBelowThree 2
  rw [show 3 - ε 2 = 11 / 4 by decide +kernel,
      show exponent 2 (2 + 3) + 1 = 48804 by decide +kernel] at h
  exact gap_of_consecutive _ _ h

/-- The gap at `2` is `ε 10`, so one more fusion takes us from `3 - ε 10` to `3`. -/
private theorem valueThree : m 3 = 1 / 2 ^ (exponent 10 13 + 2) := by
  have two : HasGap 2 10 := by
    convert gapBelowThree 0 using 1 <;> decide +kernel
  have g := gapBelowThree 10
  rw [show (3 : ℚ) = 2 + 1 by norm_num] at g
  have le := (Nat.le_add_right 10 (10 + 3)).trans (exponent_ge 10 (10 + 3))
  have h := two.succ (by decide) (le.trans (Nat.le_add_right _ 1)) g
  rw [show (2 : ℚ) + 1 = 3 by norm_num, show 10 + 3 = 13 by rfl] at h
  rw [Nat.add_assoc (exponent 10 13), show (1 : ℕ) + 1 = 2 by rfl] at h
  exact gap_of_consecutive _ _ h

/-! ## Nine Knuth arrows

Mathlib numbers the hyperoperations starting with successor, so operation
`r + 2` is Knuth's operation with `r` arrows (zero arrows for multiplication).
The width recurrence has the same pattern of iteration. -/

private theorem arrow_le (r d : ℕ) :
    ∀ k ≤ d + 2, hyperoperation (r + 2) 2 k ≤ width (r + 1) d + 2 := by
  induction r generalizing d with
  | zero =>
    intro k hk
    rw [hyperoperation_two, width]
    change 2 * k ≤ (· + 2)^[d + 1] 0 + 2
    rw [add_right_iterate_apply, smul_eq_mul]; omega
  | succ r ih =>
    induction d with
    | zero =>
      rw [width_step]
      have := width_gt (r + 1) (span (r + 1) 0)
      intro k hk
      interval_cases k
      · rw [hyperoperation_ge_three_eq_one]; omega
      · rw [hyperoperation_ge_two_eq_self (r + 1)]; omega
      · rw [hyperoperation_two_two_eq_four]; omega
    | succ d h =>
      rw [width_step]
      rintro (_ | k) hk
      · rw [hyperoperation_ge_three_eq_one]; omega
      · rw [hyperoperation_recursion (r + 2)]
        exact (ih _ _ (h k (by omega))).trans (Nat.le_succ _)

/-- Unfold the exponent twice. The two widths dominate the inner and
outer operations in one step of the hyperoperation recursion. -/
private theorem exponent_gt (r d : ℕ) :
    hyperoperation (r + 3) 2 (d + 3) < exponent (r + 2) d + 2 := by
  rw [hyperoperation_recursion (r + 2) 2 (d + 2), exponent, exponent]
  have h : hyperoperation (r + 3) 2 (d + 2) ≤ width (r + 2) d + 2 := arrow_le (r + 1) d _ le_rfl
  have := arrow_le r (width (r + 2) d + 1) (hyperoperation (r + 3) 2 (d + 2)) (by omega)
  have := exponent_ge r (width (r + 1) (width (r + 2) d + 1) + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd]; omega

example : ∃ D : ℕ, m 3 = 1 / 2 ^ D ∧ hyperoperation 11 2 16 < D := by
  refine ⟨_, valueThree, ?_⟩
  have h := exponent_gt 8 13
  rw [show 8 + 3 = 11 by rfl, show 13 + 3 = 16 by rfl, show 8 + 2 = 10 by rfl] at h
  exact h

end FusibleNumber
