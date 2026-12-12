module
public import FusibleNumber

/-!
# Small values of the fusible gap function

Given two consecutive fusible numbers `a < b`, fusing each with a suitable
`u` produces another consecutive pair. Indeed, `conj_7_1` sends any point
strictly between the new endpoints back to a fusible number in `(a, b)`.

We use this fact to check finite computations in the kernel. The search
has a depth bound. Its result is always a consecutive pair, and each
example checks separately that the pair starts at the requested input.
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

/-- Below one, start at zero and repeatedly fuse with zero. -/
private def belowOne : ℕ → ℚ × ℚ
  | 0 => (0, 1 / 2)
  | k + 1 =>
    let y := (belowOne k).2
    (y, (y + 1) / 2)

private theorem belowOne_spec (k : ℕ) :
    Consecutive (belowOne k) ∧ (belowOne k).2 = ((belowOne k).1 + 1) / 2 := by
  induction k with
  | zero =>
    norm_num [Consecutive, belowOne]
    exact ⟨.zero, isFusible_one_half, fun q h lo => by rcases zero_or_half h with a | a <;> linarith⟩
  | succ k ih =>
    rw [belowOne]
    obtain ⟨⟨fx, fy, lt, none⟩, eq⟩ := ih
    generalize (belowOne k).1 = x, (belowOne k).2 = y at *
    have hx : 0 ≤ x := by rcases zero_or_half fx with h | h <;> linarith
    refine ⟨⟨fy, ?_, by dsimp; linarith, ?_⟩, rfl⟩
    · simpa using IsFusible.fuse 0 y .zero fy (by rw [abs_lt]; constructor <;> linarith)
    intro q hq h
    change y < q ∧ q < (y + 1) / 2 at h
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
  | zero => exact (belowOne_spec 0).1
  | succ d ih =>
    rw [bracket]
    split
    · exact (belowOne_spec _).1
    · dsimp only
      exact liftPair_spec _ (ih _) (ih _) (ih _)

private theorem gap (x δ : ℚ) (d : ℕ) (eq : bracket d x = (x, x + δ)) :
    m x = δ := by
  have h := bracket_spec d x
  rw [eq] at h
  obtain ⟨_, fy, lt, none⟩ := h
  dsimp only at *
  have least : IsLeast {t : ℚ | 0 < t ∧ IsFusible (x + t)} δ := by
    refine ⟨⟨by linarith, fy⟩, ?_⟩
    rintro t ⟨ht, ft⟩
    exact le_of_not_gt fun hi => none (x + t) ft ⟨by linarith, by linarith⟩
  unfold m
  rw [dif_pos ⟨δ, least⟩]
  exact IsLeast.unique (Classical.choose_spec _) least

example : m 0 = 1 / 2 := gap _ _ 1 (by decide +kernel)
example : m (1 / 2) = 1 / 2 ^ 2 := gap _ _ 1 (by decide +kernel)
example : m 1 = 1 / 2 ^ 3 := gap _ _ 4 (by decide +kernel)
example : m (3 / 2) = 1 / 2 ^ 5 := gap _ _ 6 (by decide +kernel)
example : m (7 / 4) = 1 / 2 ^ 7 := gap _ _ 8 (by decide +kernel)
example : m 2 = 1 / 2 ^ 10 := gap _ _ 11 (by decide +kernel)
example : m (17 / 8) = 1 / 2 ^ 13 := gap _ _ 14 (by decide +kernel)
example : m (9 / 4) = 1 / 2 ^ 17 := gap _ _ 18 (by decide +kernel)
example : m (5 / 2) = 1 / 2 ^ 51 := gap _ _ 52 (by decide +kernel)

end FusibleNumber
