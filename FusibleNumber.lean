/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modified for the proof of Conjecture 7.1. The definitions and statement
are from FormalConjectures/Paper/FusibleNumber.lean.
-/
module

public import Mathlib

/-!
# Main conjecture on fusible numbers

This file proves `FusibleNumber.conj_7_1` as stated in Formal Conjectures.
Only the original definition and theorems are public.

The main induction is on the well-ordered set of fusible rationals (§10).
For each fusible `q ≥ 1`, `Good q` supplies one decomposition into a fixed
input and a reflected input. Disjointness of the intervals identifies
these inputs with those prescribed by the conjecture (§5).

* §§1–3 identify the gaps and the rows between successive limits
  using fusion trees and dyadic rounding.
* §§4–6 prove a rule for rewriting binary digits by induction on the
  fusible base point. We use the same rule at a successor
  and at a limit. §7 applies it to a difference of at most two digits.
* §§8–9 bound the least possible smaller operand by rebuilding a branch
  of its fusion tree after changing one or both children.
* §10 applies these results at the greatest limit point at or below `q - 1`,
  using zero if there is none. The initial segment below one is explicit.

*References*

- [Survey on Fusible Numbers](https://arxiv.org/abs/1202.5614), by Junyan Xu.
- [Fusible numbers and Peano Arithmetic](https://arxiv.org/abs/2003.14342),
  by Jeff Erickson, Gabriel Nivasch, and Junyan Xu.
- [Fusible numbers and Peano Arithmetic](https://doi.org/10.46298/lmcs-18%283%3A6%292022),
  Logical Methods in Computer Science, Volume 18, Issue 3 (July 28, 2022).
-/

@[expose] public section

namespace FusibleNumber

/--
A rational number is fusible if it belongs to the smallest set containing $0$ and closed under
the operation
$$
a \sim b = \frac{a + b + 1}{2}
$$
whenever $|a-b| < 1$.
-/
inductive IsFusible : ℚ → Prop
  | zero : IsFusible 0
  | fuse (a b : ℚ) : IsFusible a → IsFusible b → |a - b| < 1 → IsFusible ((a + b + 1) / 2)

/-- The rational number $1/2$ is fusible. -/
theorem isFusible_one_half : IsFusible (1 / 2 : ℚ) := by
  have h := IsFusible.fuse 0 0 IsFusible.zero IsFusible.zero (by norm_num)
  norm_num at h
  exact h

/-- The rational number $1$ is fusible. -/
theorem isFusible_one : IsFusible (1 : ℚ) := by
  have h := IsFusible.fuse (1 / 2) (1 / 2) isFusible_one_half isFusible_one_half (by norm_num)
  norm_num at h
  exact h

end FusibleNumber
end

/-! ## 1. Fusion trees and dyadic grids -/

namespace FusibleNumber

/-- The result of fusing two rational numbers. -/
def fuse (a b : ℚ) : ℚ := (a + b + 1) / 2

theorem fuse_comm (a b : ℚ) : fuse a b = fuse b a := by
  simp only [fuse, add_comm]

/-- A valid fusion is strictly larger than its left input. -/
theorem left_lt_fuse {a b : ℚ} (hab : |a - b| < 1) : a < fuse a b := by
  dsimp only [fuse]
  linarith [(abs_lt.mp hab).2]

/-- A valid fusion is strictly larger than its right input. -/
theorem right_lt_fuse {a b : ℚ} (hab : |a - b| < 1) : b < fuse a b := by
  dsimp only [fuse]
  linarith [(abs_lt.mp hab).1]

/-- Closure under fusion, with the two operands inferred. -/
theorem IsFusible.join {a b : ℚ} (ha : IsFusible a) (hb : IsFusible b)
    (h : |a - b| < 1) : IsFusible (FusibleNumber.fuse a b) :=
  IsFusible.fuse a b ha hb h

namespace IsFusible

/-- Every fusible number is nonnegative. -/
theorem nonneg {x : ℚ} (hx : IsFusible x) : 0 ≤ x := by
  induction hx <;> grind [FusibleNumber.fuse]

/-- Translating a fusion tree by a fusible value preserves fusibility. -/
theorem add {x y : ℚ} (hx : IsFusible x) (hy : IsFusible y) : IsFusible (x + y) := by
  induction hy with
  | zero => simpa using hx
  | fuse a b _ _ hv ia ib =>
    convert ia.join ib (by rwa [add_sub_add_left_eq_sub]) using 1
    dsimp [FusibleNumber.fuse]; ring

theorem add_one {x : ℚ} (hx : IsFusible x) : IsFusible (x + 1) := hx.add isFusible_one

end IsFusible

end FusibleNumber

namespace FusibleNumber.Proof

/-- `y` is the least fusible number strictly larger than `x`. -/
def IsNextFusible (x y : ℚ) : Prop :=
  IsFusible y ∧ x < y ∧
    ∀ z : ℚ, IsFusible z → x < z → y ≤ z

namespace Binary

/-- The rational binary unit `2⁻ⁿ`. -/
def unit (n : ℕ) : ℚ := 1 / (2 : ℚ) ^ n

theorem unit_pos (n : ℕ) : 0 < unit n :=
  one_div_pos.mpr (pow_pos (by norm_num) n)

/-- Larger exponents give smaller binary units. -/
theorem unit_strictAnti : StrictAnti unit := one_div_pow_strictAnti (by norm_num : (1 : ℚ) < 2)

theorem unit_anti {m n : ℕ} (h : m ≤ n) : unit n ≤ unit m := unit_strictAnti.antitone h

theorem unit_le_one (n : ℕ) : unit n ≤ 1 :=
  (unit_anti (Nat.zero_le _)).trans_eq (by norm_num [unit])

theorem unit_small {d : ℚ} (hd : 0 < d) : ∃ j, unit j < d := by
  simpa [unit, div_pow] using exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℚ) < 1)

/-- The largest binary unit strictly smaller than a positive number. -/
theorem band {t : ℚ} {h : ℕ} (lo : 0 < t) (hi : t ≤ unit h) :
    ∃ i ≥ h, unit (i + 1) < t ∧ t ≤ unit i := by
  obtain ⟨i, l, r⟩ := exists_nat_pow_near_of_lt_one lo (hi.trans (unit_le_one h))
    (by norm_num : (0 : ℚ) < 1 / 2) (by norm_num)
  simp only [div_pow, one_pow] at l r
  exact ⟨i, le_of_not_gt fun lt => l.not_ge (hi.trans (unit_anti lt)), l, r⟩

theorem unit_succ (n : ℕ) : unit (n + 1) = unit n / 2 := by
  simp [unit, pow_succ, div_mul_eq_div_div]

theorem unit_pred {n : ℕ} (pos : 0 < n) : unit (n - 1) = 2 * unit n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one, unit_succ]; ring

theorem unit_add (m n : ℕ) : unit (m + n) = unit m * unit n := by
  simp [unit, pow_add, mul_comm]

end Binary

namespace TreeHeight
open Binary

/-- A valid fusion representation of exact tree height `n`. -/
inductive Representation : ℕ → ℚ → Prop where
  | zero : Representation 0 0
  | node {m n : ℕ} {a b : ℚ} :
      Representation m a → Representation n b → |a - b| < 1 → n ≤ m →
      Representation (m + 1) (FusibleNumber.fuse a b)

/-- Keep the taller branch first. This lets height inductions follow
a longest branch without further case splits. -/
theorem Representation.fuse {m n : ℕ} {a b : ℚ} (ha : Representation m a)
    (hb : Representation n b) (hv : |a - b| < 1) :
    Representation (max m n + 1) (FusibleNumber.fuse a b) := by
  rcases le_total n m with le | le
  · rw [Nat.max_eq_left le]; exact .node ha hb hv le
  · rw [Nat.max_eq_right le, FusibleNumber.fuse_comm]
    exact .node hb ha (by rwa [abs_sub_comm]) le

/-- The dyadic grid with mesh `2⁻ⁿ`. The smallest subring of ℚ is ℤ. -/
def OnGrid (n : ℕ) (x : ℚ) : Prop := x * 2 ^ n ∈ (⊥ : Subring ℚ)

theorem onGrid_zero (n : ℕ) : OnGrid n 0 := by simp [OnGrid]

theorem onGrid_mono {m n : ℕ} {x : ℚ}
    (h : OnGrid m x) (hmn : m ≤ n) : OnGrid n x := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [OnGrid, pow_add, ← mul_assoc]
  exact mul_mem h (pow_mem (ofNat_mem _ _) _)

theorem onGrid_add_one {n : ℕ} {a : ℚ} (h : OnGrid n a) : OnGrid n (a + 1) := by
  rw [OnGrid, add_mul, one_mul]; exact add_mem h (pow_mem (ofNat_mem _ _) _)

theorem onGrid_add_unit {D : ℕ} {x : ℚ} (hg : OnGrid D x) : OnGrid D (x + unit D) := by
  simpa [OnGrid, add_mul, unit] using add_mem hg (one_mem _)

theorem onGrid_sub {K : ℕ} {x y : ℚ} (hx : OnGrid K x) (hy : OnGrid K y) : OnGrid K (x - y) := by
  rw [OnGrid, sub_mul]; exact sub_mem hx hy

theorem onGrid_sub_unit {D : ℕ} {x : ℚ} (hg : OnGrid D x) : OnGrid D (x - unit D) :=
  onGrid_sub hg (by simp [OnGrid, unit])

/-- A fusion on the finer grid determines its missing input on the coarser grid. -/
theorem onGrid_fuse_iff {a b : ℚ} {n : ℕ} (hb : OnGrid n b) :
    OnGrid (n + 1) (fuse a b) ↔ OnGrid n a := by
  rw [OnGrid, pow_succ, show fuse a b * (2 ^ n * 2) = a * 2 ^ n + (b + 1) * 2 ^ n by rw [fuse]; ring]
  exact add_mem_cancel_right (onGrid_add_one hb)

theorem onGrid_fuse {n : ℕ} {a b : ℚ}
    (ha : OnGrid n a) (hb : OnGrid n b) : OnGrid (n + 1) (fuse a b) := (onGrid_fuse_iff hb).2 ha

theorem Representation.onGrid {n : ℕ} {x : ℚ}
    (h : Representation n x) : OnGrid n x := by
  induction h with
  | zero => exact onGrid_zero 0
  | node _ _ _ le ia ib => exact onGrid_fuse ia (onGrid_mono ib le)

theorem Representation.fusible {n : ℕ} {x : ℚ}
    (h : Representation n x) : IsFusible x := by
  induction h with
  | zero => exact IsFusible.zero
  | node _ _ hv _ ha hb => exact IsFusible.join ha hb hv

theorem exists_representation_of_fusible {x : ℚ} (h : IsFusible x) :
    ∃ n : ℕ, Representation n x := by
  induction h with
  | zero => exact ⟨0, Representation.zero⟩
  | fuse _ _ _ _ hv iha ihb =>
    obtain ⟨_, ha⟩ := iha
    obtain ⟨_, hb⟩ := ihb
    exact ⟨_, ha.fuse hb hv⟩

theorem OnGrid.pos_nat {n : ℕ} {x : ℚ} (g : OnGrid n x) (pos : 0 < x) :
    ∃ j : ℕ, 0 < j ∧ x = j / (2 : ℚ) ^ n := by
  obtain ⟨i, hi⟩ := Subring.mem_bot.mp g
  have lt : 0 < i := (Int.cast_pos (R := ℚ)).mp (by rw [hi]; positivity)
  refine ⟨i.toNat, by omega, (eq_div_iff (by positivity)).mpr ?_⟩
  rw [← hi]; exact_mod_cast (Int.toNat_of_nonneg lt.le).symm

/-- Distinct ordered points on the same grid differ by at least one mesh. -/
theorem onGrid_mesh_le_sub {n : ℕ} {x y : ℚ}
    (hx : OnGrid n x) (hy : OnGrid n y) (hxy : x < y) : unit n ≤ y - x := by
  obtain ⟨j, hj, eq⟩ := (onGrid_sub hy hx).pos_nat (sub_pos.mpr hxy)
  rw [eq, unit]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hj) (by positivity)

/-- Strict inequality on a dyadic grid leaves one mesh unit of slack. -/
theorem onGrid_sub_le_one_sub_mesh {n : ℕ} {x y : ℚ}
    (hx : OnGrid n x) (hy : OnGrid n y) (hxy : x - y < 1) : x - y ≤ 1 - unit n := by
  linarith only [onGrid_mesh_le_sub hx (onGrid_add_one hy) (by linarith only [hxy])]

private theorem raise_valid {n : ℕ} {a b : ℚ} (ga : OnGrid n a) (gb : OnGrid n b)
    (ok : |a - b| < 1) : |a + unit (n + 1) - b| < 1 := by
  have slack := onGrid_sub_le_one_sub_mesh ga gb (abs_lt.mp ok).2
  have pos := unit_pos n
  grind [abs_lt, unit_succ]

/-- Raising a represented value by the next mesh yields a tree one level
taller. -/
theorem Representation.raise {n : ℕ} {z : ℚ} (h : Representation n z) :
    Representation (n + 1) (z + unit (n + 1)) := by
  induction h with
  | zero => simpa [FusibleNumber.fuse, unit] using Representation.fuse .zero .zero (by norm_num)
  | @node m k a b ha hb hab hkm raised _ =>
    have r := raised.node hb (raise_valid ha.onGrid (onGrid_mono hb.onGrid hkm) hab) (by omega)
    convert r using 1
    rw [unit_succ (m + 1)]; dsimp [FusibleNumber.fuse]; ring

theorem Representation.value_eq_zero_of_height_zero {z : ℚ}
    (h : Representation 0 z) : z = 0 := by cases h; rfl

private theorem Representation.add_one_balanced {n : ℕ} {z : ℚ}
    (h : Representation n z) : Representation (n + 2) (z + 1) := by
  have half := h.node h (by norm_num) le_rfl
  convert half.node half (by norm_num) le_rfl using 1
  simp only [FusibleNumber.fuse]; ring

/-- Lowering by the finest-grid step costs at most one level of height. -/
theorem Representation.lower {n : ℕ} {z : ℚ} (h : Representation n z) :
    0 < n → ∃ p, n - 1 ≤ p ∧ Representation p (z - unit n) := by
  induction h with
  | zero => omega
  | @node m k a b ha hb hab hkm ih _ =>
    intro _
    rw [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain rfl := Nat.eq_zero_of_le_zero hkm
      rw [ha.value_eq_zero_of_height_zero, hb.value_eq_zero_of_height_zero]
      exact ⟨0, le_rfl, by simpa [FusibleNumber.fuse, unit] using (Representation.zero : Representation 0 0)⟩
    obtain ⟨p, hp, rp⟩ := ih hm
    have pos := unit_pos m
    have room := onGrid_sub_le_one_sub_mesh (onGrid_mono hb.onGrid hkm) ha.onGrid (by grind [abs_lt])
    rcases room.lt_or_eq with lt | edge
    · refine ⟨max p k + 1, by omega, ?_⟩
      convert rp.fuse hb (by grind [abs_lt]) using 1
      grind [FusibleNumber.fuse, unit_succ]
    refine ⟨p + 2, by omega, ?_⟩
    convert rp.add_one_balanced using 1
    grind [FusibleNumber.fuse, unit_succ]

end TreeHeight

/-! ## 2. Well-ordering, dyadic rounding and immediate successors

Accessibility of the children reduces well-ordering to monotonicity on
pairs. For left limits, we round up the smaller input of a fusion and
solve for the larger input on the coarser grid. Thus a witness inside a
cell gives three facts about its right endpoint at once. It is fusible,
it is approached from below, and its maximum height is strictly greater
than its reduced binary precision.
-/

namespace Global

/-- Zero and all fusions of accessible inputs form a well-ordered set S
by monotonicity on pairs. Extending each accessible initial segment of
S to all fusibles proves accessibility by induction on S. -/
theorem fusible_isWF : {q : ℚ | IsFusible q}.IsWF := by
  let F := {q : ℚ // IsFusible q}
  let G : Set F := {q | Acc (· < ·) q}
  have g : G.IsWF := ⟨fun q => InvImage.accessible Subtype.val q.2⟩
  let f : F × F → ℚ := fun p => fuse p.1 p.2
  have mono : Monotone f := fun _ _ h =>
    div_le_div_of_nonneg_right (add_le_add_left (add_le_add (α := ℚ) h.1 h.2) _) (by norm_num)
  let S := insert 0 (f '' (G ×ˢ G))
  have wf : S.IsWF := ((g.isPWO.prod g.isPWO).image_of_monotone mono).isWF.insert 0
  -- It suffices to check accessibility on S up to the value in question.
  have extend {x} (hx : IsFusible x) :
      (∀ y ≤ x, y ∈ S → ∀ hy : IsFusible y, (⟨y, hy⟩ : F) ∈ G) → (⟨x, hx⟩ : F) ∈ G := by
    induction hx with
    | zero => exact fun cap => cap 0 le_rfl (.inl rfl) _
    | fuse a b fa fb ok ia ib =>
      intro cap
      exact cap _ le_rfl (.inr ⟨(⟨a, fa⟩, ⟨b, fb⟩),
        ⟨ia fun _ l => cap _ (l.trans (left_lt_fuse ok).le),
         ib fun _ l => cap _ (l.trans (right_lt_fuse ok).le)⟩, rfl⟩) _
  refine ⟨fun q => extend q.2 fun x _ mem => ?_⟩
  apply wf.induction mem
  intro x _ ih hx
  refine Acc.intro _ fun y lt => extend y.2 fun _ le m => ih _ m (le.trans_lt lt)

/-- Minimize a predicate over the fusible numbers. -/
theorem least_fusible {P : ℚ → Prop} (ex : ∃ x, IsFusible x ∧ P x) :
    ∃ x, IsFusible x ∧ P x ∧ ∀ y, IsFusible y → P y → x ≤ y := by
  have wf : {x | IsFusible x ∧ P x}.IsWF := fusible_isWF.mono fun _ h => h.1
  exact ⟨_, (wf.min_mem ex).1, (wf.min_mem ex).2, fun _ h t => wf.min_le ex ⟨h, t⟩⟩

/-- Every nonnegative integer is fusible. -/
theorem fusible_nat (n : ℕ) : IsFusible (n : ℚ) := by
  induction n with
  | zero => exact IsFusible.zero
  | succ n ih => simpa only [Nat.cast_add, Nat.cast_one] using ih.add_one

end Global

namespace Successors
open TreeHeight Binary

/-- A value with both a representation of height `n` and a matching upper
bound for every representation. -/
structure ExactHeightBound (n : ℕ) (z : ℚ) : Prop where
  representation : Representation n z
  bound : ∀ m, Representation m z → m ≤ n

/-- A fusible witness strictly inside a grid cell determines its left endpoint.
The least witness lowers to that endpoint, and raising any tree there gives
an upper bound on its height. -/
theorem height_of_witness {x v : ℚ} {n : ℕ} (gx : OnGrid n x) (fv : IsFusible v)
    (lo : x < v) (hi : v < x + unit n) :
    ∃ k, ExactHeightBound k x ∧ IsNextFusible x (x + unit (k + 1)) := by
  obtain ⟨y, fy, xy, least⟩ := Global.least_fusible (P := (x < ·)) ⟨v, fv, lo⟩
  obtain ⟨m, r⟩ := exists_representation_of_fusible fy
  have tall : n < m := lt_of_not_ge fun le => by
    linarith only [least _ fv lo, hi, onGrid_mesh_le_sub gx (onGrid_mono r.onGrid le) xy]
  obtain ⟨h, high, lowered⟩ := r.lower (by omega)
  have eq : y - unit m = x := by
    apply le_antisymm
    · exact le_of_not_gt fun gt => (sub_lt_self y (unit_pos m)).not_ge (least _ lowered.fusible gt)
    · exact le_sub_comm.mp (onGrid_mesh_le_sub (onGrid_mono gx tall.le) r.onGrid xy)
  rw [eq] at lowered
  obtain rfl := sub_eq_iff_eq_add.mp eq
  have upper (k : ℕ) (t : Representation k x) : k + 1 ≤ m :=
    unit_strictAnti.le_iff_ge.mp (le_of_add_le_add_left
      (least _ t.raise.fusible (lt_add_of_pos_right _ (unit_pos _))))
  have := upper h lowered
  obtain rfl : m = h + 1 := by omega
  exact ⟨h, ⟨lowered, fun k t => Nat.succ_le_succ_iff.mp (upper k t)⟩, fy, xy, least⟩

theorem exists_exact_height {x : ℚ} (fx : IsFusible x) :
    ∃ k, ExactHeightBound k x ∧ IsNextFusible x (x + unit (k + 1)) := by
  obtain ⟨n, r⟩ := exists_representation_of_fusible fx
  exact height_of_witness r.onGrid r.raise.fusible (lt_add_of_pos_right _ (unit_pos _))
    (add_lt_add_right (unit_strictAnti (Nat.lt_succ_self n)) _)

theorem ExactHeightBound.next {n : ℕ} {x : ℚ} (h : ExactHeightBound n x) :
    IsNextFusible x (x + unit (n + 1)) := by
  obtain ⟨k, g, step⟩ := exists_exact_height h.representation.fusible
  rwa [le_antisymm (g.bound _ h.representation) (h.bound _ g.representation)]

theorem ExactHeightBound.advance {n : ℕ} {x : ℚ} (h : ExactHeightBound n x) :
    ExactHeightBound (n + 1) (x + unit (n + 1)) := by
  refine ⟨h.representation.raise, fun m r => le_of_not_gt fun gt => ?_⟩
  obtain ⟨_, _, low⟩ := r.lower (by omega)
  exact (sub_lt_self _ (unit_pos m)).not_ge
    (h.next.2.2 _ low.fusible (by linarith only [unit_strictAnti gt]))

/-- Index the successive points approaching `z + 2⁻ʰ` by their heights. -/
theorem row_height {z : ℚ} {h i : ℕ} (hb : ExactHeightBound h z) (hi : h ≤ i) :
    ExactHeightBound i (z + unit h - unit i) := by
  induction i, hi using Nat.le_induction with
  | base => simpa using hb
  | succ i _ ih => convert ih.advance using 1; rw [unit_succ]; ring

theorem row_next {z : ℚ} {h i : ℕ} (hb : ExactHeightBound h z) (hi : h ≤ i) :
    IsNextFusible (z + unit h - unit i) (z + unit h - unit (i + 1)) := by
  convert (row_height hb hi).next using 1
  rw [unit_succ]; ring

end Successors

namespace Accumulation

/-- A left accumulation point of the fusible numbers. -/
def FromBelow (x : ℚ) : Prop := ∀ r < x, ∃ y, IsFusible y ∧ r < y ∧ y < x

open Binary Successors

/-- Every left limit above the first point of a row is at least its endpoint. -/
theorem row_le_limit {z x : ℚ} {h : ℕ} (hb : ExactHeightBound h z)
    (hl : FromBelow x) (hzx : z < x) : z + unit h ≤ x := by
  by_contra! lt
  have below (i) (hi : h ≤ i) : z + unit h - unit i < x := by
    induction i, hi using Nat.le_induction with
    | base => simpa using hzx
    | succ i hi ih =>
      obtain ⟨y, fy, lo, yx⟩ := hl _ ih
      exact ((row_next hb hi).2.2 y fy lo).trans_lt yx
  obtain ⟨k, hk⟩ := unit_small (sub_pos.mpr lt)
  linarith only [below (h + k) (by omega), hk, unit_anti (Nat.le_add_left k h)]

private theorem zero_height : ExactHeightBound 0 0 := by
  refine ⟨.zero, fun m t => le_of_not_gt fun pos => ?_⟩
  obtain ⟨_, _, s⟩ := t.lower pos
  exact (sub_lt_self _ (unit_pos _)).not_ge s.fusible.nonneg

/-- Translating the finite successors of zero. -/
theorem add_one_sub_unit {z : ℚ} (hz : IsFusible z) (n : ℕ) : IsFusible (z + 1 - unit n) := by
  simpa [unit, ← add_sub_assoc] using
    hz.add (row_height zero_height (Nat.zero_le n)).representation.fusible

theorem FromBelow.join {a b : ℚ} (hb : FromBelow b) (ha : IsFusible a)
    (hv : |a - b| < 1) : FromBelow (fuse a b) := by
  intro t ht
  have cut : max (a - 1) (2 * t - a - 1) < b := by grind [abs_lt, fuse]
  obtain ⟨y, hy, high, low⟩ := hb _ cut
  refine ⟨_, ha.join hy ?_, ?_, ?_⟩ <;> grind [abs_lt, fuse]

end Accumulation

/-- `a` occurs as the smaller input of a fusion yielding `y`. -/
def LeftInput (y a : ℚ) : Prop :=
  ∃ b, IsFusible b ∧ a ≤ b ∧ |a - b| < 1 ∧ fuse a b = y

theorem children {y : ℚ} (hy : IsFusible y) (hpos : 0 < y) :
    ∃ a, IsFusible a ∧ LeftInput y a := by
  cases hy with
  | zero => exact (lt_irrefl _ hpos).elim
  | fuse a b ha hb hv =>
    rcases le_total a b with le | le
    · exact ⟨a, ha, b, hb, le, hv, rfl⟩
    · exact ⟨b, hb, a, ha, le, by rwa [abs_sub_comm], fuse_comm b a⟩

namespace TreeHeight
open Binary

/-- The upper endpoint is excluded. At an interior least witness, lowering
one finest unit stays in the cell and contradicts minimality. -/
theorem grid_start_fusible_of_witness {D : ℕ} {x v : ℚ}
    (hg : OnGrid D x) (hv : IsFusible v) (hxv : x ≤ v) (hvend : v < x + unit D) :
    IsFusible x := by
  rcases hxv.eq_or_lt with rfl | hxv
  · exact hv
  obtain ⟨_, h, _⟩ := Successors.height_of_witness hg hv hxv hvend
  exact h.representation.fusible

private theorem round_up (n : ℕ) (x : ℚ) :
    ∃ a, OnGrid n a ∧ a - unit n < x ∧ x ≤ a := by
  let d := (2 : ℚ) ^ n
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨(⌈x * d⌉ : ℚ) / d, Subring.mem_bot.mpr ⟨_, (div_mul_cancel₀ _ hd.ne').symm⟩, ?_,
    (le_div_iff₀ hd).mpr (Int.le_ceil _)⟩
  rw [unit, ← sub_div, div_lt_iff₀ hd]
  linarith only [Int.ceil_lt_add_one (x * d)]

open Accumulation Successors

/-- Data inherited when rounding a fusion up to a grid point. -/
structure RowLimit (x : ℚ) : Prop where
  fusible : IsFusible x
  limit : FromBelow x
  grid : ∀ {n}, ExactHeightBound n x → 2 ≤ n ∧ OnGrid (n - 1) x

private theorem RowLimit.translate {a : ℚ} (ha : IsFusible a) : RowLimit (a + 1) := by
  refine ⟨ha.add_one, ?_, fun {n} h => ?_⟩
  · intro r hr
    obtain ⟨j, hj⟩ := unit_small (sub_pos.mpr hr)
    exact ⟨_, add_one_sub_unit ha j, by linarith only [hj], sub_lt_self _ (unit_pos j)⟩
  obtain ⟨m, r⟩ := exists_representation_of_fusible ha
  have := h.bound _ r.add_one_balanced
  exact ⟨by omega, onGrid_add_one (onGrid_mono r.onGrid (by omega))⟩

/-- Raising the sibling of a limit child gives another limit. The spacing
of limits therefore forces the sibling to be strictly shorter. -/
private theorem RowLimit.join {a b : ℚ} (ha : IsFusible a)
    (hb : RowLimit b) (hv : |a - b| ≤ 1) : RowLimit (fuse a b) := by
  rcases hv.eq_or_lt with edge | hv
  · rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp edge with eq | eq
    · exact (show fuse a b = b + 1 by dsimp [fuse]; linarith) ▸ RowLimit.translate hb.fusible
    · exact (show fuse a b = a + 1 by dsimp [fuse]; linarith) ▸ RowLimit.translate ha
  refine ⟨ha.join hb.fusible hv, hb.limit.join ha hv, fun {n} h => ?_⟩
  obtain ⟨p, rp⟩ := exists_representation_of_fusible ha
  obtain ⟨q, rq, _⟩ := exists_exact_height hb.fusible
  obtain ⟨wide, gb⟩ := hb.grid rq
  have bound := h.bound _ (rp.fuse rq.representation hv)
  have lt : p + 1 < n := by
    by_contra! ge
    have lim := hb.limit.join rp.raise.fusible (raise_valid rp.onGrid (onGrid_mono gb (by omega)) hv)
    have sep := row_le_limit h lim (by rw [fuse, fuse]; linarith [unit_pos (p + 1)])
    rw [fuse, fuse] at sep
    linarith only [sep, unit_anti ge, unit_pos (p + 1)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ⟨by omega, onGrid_fuse (onGrid_mono rp.onGrid (by omega)) (onGrid_mono gb (by omega))⟩

/-- Round up the smaller operand on the coarser grid. The other operand
is within one mesh of its original value. At least one operand rounds
strictly upwards, so we can propagate the induction hypothesis. -/
private theorem round_cell {n : ℕ} {x y : ℚ} (grid : OnGrid n x) (fy : IsFusible y)
    (low : x - unit n < y) (high : y < x) : RowLimit x := by
  induction n generalizing x y with
  | zero =>
    obtain ⟨k, hk, rfl⟩ := grid.pos_nat (fy.nonneg.trans_lt high)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simpa using RowLimit.translate (Global.fusible_nat k)
  | succ n ih =>
    have hy : 0 < y := by
      linarith only [low, onGrid_mesh_le_sub (onGrid_zero _) grid (fy.nonneg.trans_lt high)]
    obtain ⟨a, fa, b, fb, ab, hv, rfl⟩ := children fy hy
    obtain ⟨A, ga, la, ha⟩ := round_up n a
    let B := 2 * x - 1 - A
    have eq : x = fuse A B := by dsimp [B, fuse]; ring
    have gb : OnGrid n B := (onGrid_fuse_iff ga).1 (by rwa [fuse_comm, ← eq])
    rw [eq]
    have lb : B - unit n < b := by grind [fuse, unit_succ]
    have ub : b < B + unit n := by grind [fuse]
    have ok : |A - B| ≤ 1 := by
      have upper := onGrid_mesh_le_sub (onGrid_add_one gb) ga
      have lower := onGrid_mesh_le_sub (onGrid_add_one ga) gb
      have := unit_le_one n
      grind [abs_le, abs_lt]
    rcases ha.eq_or_lt with rfl | h
    · exact RowLimit.join fa (ih gb fb lb (by grind [fuse])) ok
    have fB := (lt_or_ge b B).elim (fun h => (ih gb fb lb h).fusible)
      (fun h => grid_start_fusible_of_witness gb fb h ub)
    rw [fuse_comm]
    exact RowLimit.join fB (ih ga fa la h) (by rwa [abs_sub_comm])

end TreeHeight

/-! ## 3. Accumulation points and rows of finite successors

If the maximum height at `x` is `h`, the finite successors of `x` approach
`x + 2⁻ʰ`. This endpoint has height two for the row starting at zero
and height `h + 1` for a row starting at a left limit. Iterating the
latter rule gives the successive limits below `x + 2 · 2⁻ʰ`. In §6 we
combine both rows to bound the number of binary digits in a deficit.
-/

namespace TreeHeight
open Binary

/-- If a tree has height n + 2 and its value lies on grid n > 0,
subtracting three units of grid n + 2 gives another fusible number. -/
private theorem drop_three {n : ℕ} {x : ℚ} (r : Representation (n + 2) x)
    (grid : OnGrid n x) (hn : 0 < n) : IsFusible (x - 3 * unit (n + 2)) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    cases r with
    | @node _ k a b ha hb ok le =>
      have small : unit (n + 2) ≤ 1 / 4 := (unit_anti (by omega : 2 ≤ n + 2)).trans_eq (by norm_num [unit])
      -- Equal heights allow us to lower the larger child first.
      have same {a b : ℚ} (ha : Representation (n + 2) a) (hb : Representation (n + 2) b)
          (ok : |a - b| < 1) (ab : a ≤ b) : IsFusible (fuse a b - 3 * unit (n + 3)) := by
        obtain ⟨p, hp, rp⟩ := hb.lower (by omega)
        obtain ⟨_, _, rr⟩ := rp.lower (by omega)
        have pos := unit_pos (n + 2)
        rcases lt_or_ge p (n + 2) with lt | ge
        · rw [show p = n + 1 by omega] at rr
          convert ha.fusible.join rr.fusible ?_ using 1 <;> grind [fuse, abs_lt, unit_succ]
        have step := grid_start_fusible_of_witness
          (onGrid_sub_unit (onGrid_sub_unit hb.onGrid)) rr.fusible
          (by linarith only [unit_anti ge]) (by linarith only [unit_pos p])
        obtain ⟨_, _, ra⟩ := ha.lower (by omega)
        convert ra.fusible.join step ?_ using 1 <;> grind [fuse, abs_lt, unit_succ]
      rcases le.eq_or_lt with rfl | lt
      · rcases le_total a b with ab | ba
        · exact same ha hb ok ab
        rw [fuse_comm]; exact same hb ha (by rwa [abs_sub_comm]) ba
      obtain ⟨_, _, ra⟩ := ha.lower (by omega)
      have pos := unit_pos (n + 2)
      -- If the heights differ by one, lower both children.
      rcases (show k ≤ n + 1 by omega).eq_or_lt with rfl | short
      · obtain ⟨_, _, rb⟩ := hb.lower (by omega)
        have ga := (onGrid_fuse_iff hb.onGrid).mp (onGrid_mono grid (by omega))
        have slack := raise_valid ga hb.onGrid ok
        convert ra.fusible.join rb.fusible ?_ using 1 <;> grind [fuse, abs_lt, unit_succ]
      -- Otherwise both inputs lie on the coarser grid.
      have gb := onGrid_mono hb.onGrid (show k ≤ n by omega)
      have ga := (onGrid_fuse_iff gb).mp grid
      have big : 0 < n := Nat.pos_of_ne_zero fun zero => by
        subst n
        obtain rfl : k = 0 := by omega
        have bound := onGrid_sub_le_one_sub_mesh ga gb (abs_lt.mp ok).2
        norm_num [unit, hb.value_eq_zero_of_height_zero] at bound
        linarith only [bound, ra.fusible.nonneg, unit_pos 2]
      have slack := onGrid_sub_le_one_sub_mesh gb ga (by grind [abs_lt])
      convert (ih ha ga big).join hb.fusible ?_ using 1 <;> grind [fuse, abs_lt, unit_succ]

end TreeHeight

namespace Accumulation
open Binary TreeHeight Successors

/-- Locate a rational in the half-open intervals of a geometric sequence. -/
theorem row_interval {x z : ℚ} {h : ℕ} (lo : x ≤ z) (hi : z < x + unit h) :
    ∃ i ≥ h, x + unit h - unit i ≤ z ∧ z < x + unit h - unit (i + 1) := by
  obtain ⟨i, le, l, r⟩ := band (sub_pos.mpr hi) (show x + unit h - z ≤ unit h by linarith only [lo])
  exact ⟨i, le, by linarith only [r], by linarith only [l]⟩

/-- The first successor already lies inside the cell just below the row endpoint. -/
theorem row_limit {z : ℚ} {h : ℕ} (hb : ExactHeightBound h z) : RowLimit (z + unit h) :=
  round_cell (onGrid_add_unit hb.representation.onGrid) hb.next.1
    (by simpa using hb.next.2.1) (add_lt_add_right (unit_strictAnti (Nat.lt_succ_self h)) _)

/-- At zero the first limit has height two. At subsequent row heads
the height increases by one. Both bounds follow from the same grid argument. -/
theorem first_row_exact {h : ℕ} {z : ℚ} (hg : OnGrid (h - 1) z) (hb : ExactHeightBound h z) :
    ExactHeightBound (max 2 (h + 1)) (z + unit h) := by
  obtain ⟨m, bound, _⟩ := exists_exact_height (row_limit hb).fusible
  obtain ⟨wide, endGrid⟩ := (row_limit hb).grid bound
  -- On the common grid the two limits must be at least one mesh apart.
  have gap := onGrid_mesh_le_sub (onGrid_mono hg (Nat.le_max_left _ _))
    (onGrid_mono endGrid (Nat.le_max_right _ _))
    (lt_add_of_pos_right _ (unit_pos h))
  rw [add_sub_cancel_left, unit_strictAnti.le_iff_ge] at gap
  suffices m = max 2 (h + 1) from this ▸ bound
  by_contra! tall
  -- The witness would lie between two consecutive members of the row.
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 2 := ⟨m - 2, by omega⟩
  have fy := drop_three bound.representation
    (onGrid_mono (onGrid_add_unit hb.representation.onGrid) (by omega)) (by omega)
  have next := (row_next hb (show h ≤ i by omega)).2.2 _ fy
  grind [unit_succ, unit_pos]

/-- The same indexing applies to successive limits, with twice the spacing. -/
theorem first_limits {h i : ℕ} {z : ℚ} (hl : RowLimit z) (hb : ExactHeightBound h z) (hi : h ≤ i) :
    ExactHeightBound i (z + 2 * unit h - 2 * unit i) ∧ RowLimit (z + 2 * unit h - 2 * unit i) := by
  induction i, hi using Nat.le_induction with
  | base => simpa using And.intro hb hl
  | succ i _ ih =>
    rw [show z + 2 * unit h - 2 * unit (i + 1) = z + 2 * unit h - 2 * unit i + unit i by
      rw [unit_succ]; ring]
    obtain ⟨wide, grid⟩ := ih.2.grid ih.1
    exact ⟨by simpa [max_eq_right (by omega : 2 ≤ i + 1)] using first_row_exact grid ih.1, row_limit ih.1⟩

end Accumulation

namespace FiniteRow
open Binary
attribute [local irreducible] unit

theorem row_below_limit {B y : ℚ} {n : ℕ} (height : Successors.ExactHeightBound n B)
    (fy : IsFusible y) (lo : B ≤ y)
    (hi : y < B + unit n) : ∃ k ≥ n, y = B + unit n - unit k := by
  obtain ⟨k, hk, low, high⟩ := Accumulation.row_interval lo hi
  refine ⟨k, hk, le_antisymm (le_of_not_gt fun lt => ?_) low⟩
  exact high.not_ge ((Successors.row_next height hk).2.2 _ fy lt)

/-- There are no other fusible numbers below one. -/
theorem below_one {x : ℚ} (hx : IsFusible x) (lt : x < 1) : ∃ n, x = 1 - unit n := by
  obtain ⟨n, _, hn⟩ := row_below_limit Accumulation.zero_height hx hx.nonneg (by simpa [unit])
  exact ⟨n, by simpa [unit] using hn⟩

end FiniteRow

/-! ## 4. Counting binary digits in dyadic deficits

A deficit is the difference between an upper bound and a point below it.
Removed digits are distinct. Inserted digits may repeat, so the prefix
arguments can combine them by multiset addition. Comparing the least
significant digits first avoids carrying altogether.
-/

namespace DeficitSet

abbrev Bits := Finset ℤ

def unit (k : ℤ) : ℚ := (2 : ℚ) ^ (-k)

def value (s : Bits) : ℚ := ∑ k ∈ s, unit k

def mass (s : Multiset ℤ) : ℚ := (s.map unit).sum

theorem unit_pos (k : ℤ) : 0 < unit k := zpow_pos (by norm_num) _

theorem unit_anti {a b : ℤ} (h : a ≤ b) : unit b ≤ unit a :=
  zpow_le_zpow_right₀ (by norm_num) (neg_le_neg h)

theorem unit_nat (n : ℕ) : unit n = Binary.unit n := by
  simp [unit, Binary.unit]

/-- Extend a binary prefix by one strictly later digit. -/
theorem append {P : Bits} {x : ℤ} (later : ∀ i ∈ P, i < x) :
    ∃ Q : Bits, (∀ i ∈ Q, i ≤ x) ∧ Q.card = P.card + 1 ∧ value Q = unit x + value P := by
  have fresh : x ∉ P := fun hx => (later x hx).false
  exact ⟨insert x P, by grind, Finset.card_insert_of_notMem fresh, Finset.sum_insert fresh⟩

theorem scale_unit (p k : ℤ) : unit (p - k) = (2 : ℚ) ^ k * unit p := by
  simp [unit, sub_eq_add_neg, zpow_add₀]

/-- A sum of digits no smaller than 2⁻ᵏ is a multiple of that mesh. -/
private theorem aligned {k : ℤ} {A : Multiset ℤ} (h : ∀ i ∈ A, i ≤ k) :
    TreeHeight.OnGrid 0 (mass A / unit k) := by
  rw [TreeHeight.OnGrid, pow_zero, mul_one, mass, div_eq_mul_inv, ← Multiset.sum_map_mul_right]
  refine multiset_sum_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
  rw [← div_eq_mul_inv, unit, unit, ← zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0),
    ← Int.toNat_of_nonneg (sub_nonneg.mpr (neg_le_neg (h _ hi))), zpow_natCast]
  exact pow_mem (ofNat_mem _ _) _

/-- With h spare digits the prefix is ahead by at least 2ʰ−1 cells.
Strip its smallest digit and double the grid width at each step. -/
theorem rounding {J h : ℕ} {P : Bits} {A : Multiset ℤ}
    (box : ∀ i ∈ P, i ≤ (J : ℤ)) (paid : A.card + h ≤ P.card)
    (hi : mass A < value P + Binary.unit J) :
    ((2 : ℚ) ^ h - 1) * Binary.unit J ≤ value P - mass A := by
  rw [← unit_nat] at hi ⊢
  generalize (J : ℤ) = j at *
  induction P using Finset.induction_on_max generalizing A j h with
  | empty => simp at paid; simp [paid, mass, value]
  | @insert k s lt ih =>
    have fresh : k ∉ s := fun hk => (lt k hk).false
    have mesh := unit_anti (box _ (Finset.mem_insert_self k s))
    have dbl : unit (k - 1) = 2 * unit k := by simpa using scale_unit k 1
    have box' : ∀ i ∈ s, i ≤ k - 1 := by grind
    rw [Finset.card_insert_of_notMem fresh] at paid
    rw [show value (insert k s) = unit k + value s from Finset.sum_insert fresh] at hi ⊢
    cases h with
    | succ h =>
      have prev := ih (A := A) (h := h) (by omega) _ box' (by linarith only [mesh, hi, dbl])
      rw [dbl] at prev
      rw [pow_succ]
      nlinarith only [prev, mesh, one_le_pow₀ (n := h) (by norm_num : (1 : ℚ) ≤ 2)]
    | zero =>
      simp only [pow_zero, sub_self, zero_mul, sub_nonneg]
      by_contra! gt
      -- If A had no matching or smaller digit, its sum and value s
      -- would be separated by a whole cell of the coarser grid.
      obtain ⟨i, hi', ki⟩ : ∃ i ∈ A, k ≤ i := by
        by_contra! large
        have gl : TreeHeight.OnGrid 0 (value s / unit (k - 1)) := aligned (A := s.val) box'
        have gap := TreeHeight.onGrid_mesh_le_sub gl (aligned (A := A) (by grind))
          (div_lt_div_of_pos_right (by linarith only [gt, unit_pos k]) (unit_pos _))
        rw [← sub_div, le_div_iff₀ (unit_pos _), show Binary.unit 0 = 1 by norm_num [Binary.unit]] at gap
        linarith only [gap, dbl, mesh, hi]
      obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hi'
      rw [show mass (i ::ₘ B) = unit i + mass B by simp [mass]] at hi gt
      have prev := ih (A := B) (h := 0) (by simpa using paid) _ box'
        (by linarith only [dbl, hi, mesh, unit_pos i])
      rw [pow_zero] at prev
      linarith only [prev, gt, unit_anti ki]

/-- Every admissible rewrite moves the point to the right or fixes it.
The center z and the grid may change at the next step. -/
theorem rewrite_le {J h : ℕ} {P : Bits} {E : Multiset ℤ} {z b y : ℚ}
    (box : ∀ i ∈ P, i ≤ (J : ℤ)) (paid : E.card + h ≤ P.card) (pos : 0 < z - b)
    (hi : z - y ≤ Binary.unit J) (eq : z - y = (2 : ℚ) ^ h * (z - b) + mass E - value P) :
    b ≤ y := by
  have two := one_le_pow₀ (n := h) (by norm_num : (1 : ℚ) ≤ 2)
  have bound := rounding box paid (by linarith only [eq, hi, mul_pos (zero_lt_one.trans_le two) pos])
  by_contra! lt
  have small : z - b ≤ Binary.unit J := by linarith only [hi, lt]
  linarith only [bound, lt, eq, mul_le_mul_of_nonneg_left small (sub_nonneg.mpr two)]

open TreeHeight (OnGrid)

/-- Read the binary digits of a nonnegative grid multiple. -/
theorem digits {g : ℕ} {r : ℚ} (grid : OnGrid g r) (pos : 0 ≤ r) :
    ∃ P : Bits, (∀ i ∈ P, i ≤ (g : ℤ)) ∧ value P = r := by
  rcases pos.eq_or_lt with rfl | pos
  · exact ⟨∅, by simp, rfl⟩
  obtain ⟨n, _, eq⟩ := grid.pos_nat pos
  let shift : ℕ ↪ ℤ := ⟨fun i => (g : ℤ) - i, by intros i j h; dsimp at h; omega⟩
  have sh (i : ℕ) : shift i = (g : ℤ) - i := rfl
  refine ⟨n.bitIndices.toFinset.map shift, by simp [sh], ?_⟩
  have sum : ∑ i ∈ n.bitIndices.toFinset, (2 : ℚ) ^ i = n := by
    exact_mod_cast Finset.sum_toFinset_bitIndices_two_pow n
  simp only [value, Finset.sum_map, sh, scale_unit,
    zpow_natCast, ← Finset.sum_mul, sum, unit_nat, Binary.unit, eq, div_eq_mul_inv, one_mul]

end DeficitSet

/-! ## 5. The prescribed decomposition at a point

Write `g = maxHeight e + 1` for the gap exponent at `e`. Index the cells
by the exponent `c = g + n`. The left endpoint and the prescribed
operand are each a distance `2⁻ᶜ` below their respective ceilings.
-/

namespace Coordinates
open Binary TreeHeight
noncomputable section

/-- The greatest height of a representation, with zero as a default. -/
def maxHeight (e : ℚ) : ℕ := by
  classical
  exact if h : IsFusible e then (Successors.exists_exact_height h).choose else 0

theorem height_exact {e : ℚ} (he : IsFusible e) : Successors.ExactHeightBound (maxHeight e) e := by
  rw [maxHeight, dif_pos he]
  exact (Successors.exists_exact_height he).choose_spec.1

attribute [local irreducible] maxHeight unit

theorem height_eq {e : ℚ} {n : ℕ} (h : Successors.ExactHeightBound n e) : maxHeight e = n := by
  have g := height_exact h.representation.fusible
  exact le_antisymm (h.bound _ g.representation) (g.bound _ h.representation)

theorem gap_next {e : ℚ} (he : IsFusible e) : IsNextFusible e (e + unit (maxHeight e + 1)) :=
  (height_exact he).next

theorem gap_le_half (e : ℚ) : unit (maxHeight e + 1) ≤ 1 / 2 :=
  (unit_anti (Nat.succ_pos _)).trans_eq (by norm_num [unit])

def monoPoint (e : ℚ) (c : ℕ) : ℚ := e + 1 + unit (maxHeight e + 1) - unit c

def fixed (e : ℚ) (c : ℕ) : ℚ := e + unit (maxHeight e) - unit c

theorem monoPoint_ge {e : ℚ} {c : ℕ} (hc : maxHeight e + 1 ≤ c) : e + 1 ≤ monoPoint e c :=
  le_sub_iff_add_le.mpr (add_le_add_right (unit_anti hc) _)

theorem fusion_interval {e : ℚ} {c : ℕ} {x : ℚ}
    (hc : maxHeight e + 1 ≤ c)
    (hlo : e + 1 - unit c ≤ x) (hhi : x < e + 1) :
    fixed e c ≤ x ∧ |fixed e c - x| < 1 ∧
      monoPoint e c ≤ fuse (fixed e c) x ∧ fuse (fixed e c) x < monoPoint e (c + 1) := by
  rw [fixed, abs_lt, monoPoint, monoPoint, unit_succ c]
  unfold fuse
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith [unit_anti hc, unit_pos c, unit_le_one (maxHeight e), unit_succ (maxHeight e)]

/-- The fixed inputs form the successor row. Their heights are exactly
the indices, including the row head at index `maxHeight e`. -/
theorem fixed_height {e : ℚ} (he : IsFusible e) {c : ℕ} (hc : maxHeight e ≤ c) :
    Successors.ExactHeightBound c (fixed e c) :=
  Successors.row_height (height_exact he) hc

theorem fixed_fusible {e : ℚ} (he : IsFusible e) {c : ℕ} (hc : maxHeight e ≤ c) :
    IsFusible (fixed e c) := (fixed_height he hc).representation.fusible

/-- At or above one, require just one decomposition. Its cell is unique. -/
def Good (z : ℚ) : Prop :=
  1 ≤ z → ∃ e c b, IsFusible e ∧ maxHeight e + 1 ≤ c ∧
    IsFusible b ∧ e + 1 - unit c ≤ b ∧ b < e + 1 ∧ z = fuse (fixed e c) b

/-- A cell determines the reflected input. Within this cell, prescribing
the decomposition is equivalent to fusibility of that input. -/
theorem decompose {e z : ℚ} (he : IsFusible e) {c : ℕ} (ce : maxHeight e + 1 ≤ c)
    (hc : monoPoint e c ≤ z ∧ z < monoPoint e (c + 1)) :
    ∃ b, e + 1 - unit c ≤ b ∧ b < e + 1 ∧ z = fuse (fixed e c) b ∧
      (Good z → IsFusible b) ∧ (IsFusible b → IsFusible z ∧ Good z) := by
  let b := 2 * z - 1 - fixed e c
  have eq : z = fuse (fixed e c) b := by dsimp [fuse, b]; ring
  have range : e + 1 - unit c ≤ b ∧ b < e + 1 := by
    rw [monoPoint, monoPoint, unit_succ c, unit_succ (maxHeight e)] at hc
    dsimp only [b, fixed]
    constructor <;> linarith only [hc.1, hc.2]
  refine ⟨b, range.1, range.2, eq, ?_, fun fb => ⟨?_, fun _ =>
    ⟨e, c, b, he, ce, fb, range.1, range.2, eq⟩⟩⟩
  · intro hz
    have lo := (monoPoint_ge ce).trans hc.1
    have hi := hc.2.trans (sub_lt_self _ (unit_pos _))
    obtain ⟨f, d, x, hf, df, hx, bl, bh, rep⟩ := hz (by linarith only [lo, he.nonneg])
    obtain ⟨_, _, hd⟩ := fusion_interval df bl bh
    rw [← rep] at hd
    have same : e = f := by
      have lo' := (monoPoint_ge df).trans hd.1
      have hi' := hd.2.trans (sub_lt_self _ (unit_pos _))
      have left := (gap_next he).2.2 f hf
      have right := (gap_next hf).2.2 e he
      grind
    subst f
    have mono : Monotone (monoPoint e) := fun _ _ h => sub_le_sub_left (unit_anti h) _
    obtain rfl : c = d := by
      by_contra ne
      exact Set.disjoint_left.mp (mono.pairwise_disjoint_on_Ico_succ ne) hc hd
    convert hx using 1
    dsimp only [b]; rw [rep, fuse]; ring
  · exact eq ▸ (fixed_fusible he (Nat.le_of_succ_le ce)).join fb
      (fusion_interval ce range.1 range.2).2.1

end

attribute [local irreducible] maxHeight unit

open Successors Accumulation

theorem one_le_of_limit {x : ℚ} (hx : RowLimit x) : 1 ≤ x := by
  obtain ⟨_, hy, _, lt⟩ := hx.limit (x - 1) (by linarith)
  simpa [unit] using row_le_limit zero_height hx.limit (hy.nonneg.trans_lt lt)

/-- A positive point which is not a limit is the immediate successor
of the point obtained by lowering a tallest tree. -/
private theorem predecessor {x : ℚ} (fx : IsFusible x) (hn : ¬ (x = 0 ∨ RowLimit x))
    {k : ℕ} (grid : OnGrid k x) (bound : k ≤ maxHeight x) :
    ∃ e, IsFusible e ∧ k = maxHeight e + 1 ∧ x = e + unit (maxHeight e + 1) := by
  have t := (height_exact fx).representation
  obtain ⟨_, _, low⟩ := t.lower (Nat.pos_of_ne_zero fun h => hn (.inl (h ▸ t).value_eq_zero_of_height_zero))
  have lt := sub_lt_self x (unit_pos (maxHeight x))
  obtain rfl := bound.eq_of_not_lt fun h =>
    hn (.inr (round_cell grid low.fusible (sub_lt_sub_left (unit_strictAnti h) x) lt))
  have step := gap_next low.fusible
  have eq := (step.2.2 _ fx lt).eq_of_not_lt (fun h => hn (.inr (round_cell t.onGrid step.1 step.2.1 h)))
  exact ⟨_, low.fusible, unit_strictAnti.injective (by linarith only [eq]), eq.symm⟩

/-- The least point whose row extends beyond r must be a row head,
since two consecutive points have the same row endpoint. -/
theorem select_row {r : ℚ} (pos : 0 ≤ r) :
    ∃ p, IsFusible p ∧ (p = 0 ∨ RowLimit p) ∧ p ≤ r ∧ r < p + unit (maxHeight p) := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  obtain ⟨p, fp, hi, least⟩ := Global.least_fusible (P := fun p => r < p + unit (maxHeight p))
    ⟨n, Global.fusible_nat n, hn.trans (lt_add_of_pos_right _ (unit_pos _))⟩
  have head : p = 0 ∨ RowLimit p := by
    by_contra h
    obtain ⟨e, fe, he, ep⟩ := predecessor fp h (height_exact fp).representation.onGrid le_rfl
    rw [he] at hi
    have le := least _ fe (by linarith only [ep, hi, unit_succ (maxHeight e)])
    linarith only [le, ep, unit_pos (maxHeight e + 1)]
  refine ⟨p, fp, head, ?_, hi⟩
  rcases head with rfl | hp
  · exact pos
  by_contra! lt
  obtain ⟨a, fa, ra, ap⟩ := hp.limit _ lt
  exact ap.not_ge (least _ fa (ra.trans (lt_add_of_pos_right _ (unit_pos _))))

end Coordinates

/-! ## 6. Rewriting binary digits below a translated point

A single induction on a fusible point `x` handles all three cases.
* At zero the target deficit must be a power of two.
* At a limit choose `k` with `2⁻ᵏ < t ≤ 2 · 2⁻ᵏ` for the target deficit
  `t`. Both points are below `x - 2⁻ᵏ + 1` by §4. Apply the induction
  hypothesis at `x - 2⁻ᵏ`, keeping the same target.
* At a successor, reflect the target down to the preceding point.
  Use the new digit to reflect the source too or to double its deficit.
-/

namespace Coordinates.Prefix
open Binary TreeHeight
open DeficitSet (Bits value mass)
attribute [local irreducible] unit maxHeight DeficitSet.unit

/-- One reflection at a successor. -/
theorem reflect {e y : ℚ} {J : ℕ} (en : IsFusible e) (mesh : maxHeight e + 1 ≤ J)
    (lo : monoPoint e J ≤ y) (hi : y < e + 1 + unit (maxHeight e + 1)) :
    ∃ d ≥ J, ∃ w, e + 1 - unit d ≤ w ∧ w < e + 1 ∧
      2 * y = e + 1 + unit (maxHeight e) + w - unit d ∧
      (Good y → IsFusible w) ∧ (IsFusible w → IsFusible y ∧ Good y) := by
  unfold monoPoint at lo
  obtain ⟨d, jd, l, h⟩ := Accumulation.row_interval lo (by rwa [sub_add_cancel])
  rw [sub_add_cancel] at l h
  obtain ⟨w, low, up, eq, back, lift⟩ := decompose en (mesh.trans jd) ⟨l, h⟩
  refine ⟨d, jd, w, low, up, ?_, back, lift⟩
  rw [eq, fuse, fixed]; ring

/-- Rewrite below `x + 1` using decompositions only up to the source `b`.
The offset `2⁻ᵏ` cancels for `h = 0`. When the target is reflected at
a successor we keep the same center by decreasing `k` by one. -/
theorem transfer {x : ℚ} (fx : IsFusible x) :
  ∀ {k J h : ℕ} {P : Bits} {E : Multiset ℤ} {b y : ℚ}, OnGrid k x → k ≤ J →
  IsFusible b → (∀ q ≤ b, IsFusible q → Good q) → b < x + 1 →
  x + 1 - unit J ≤ y → y < x + 1 → (∀ i ∈ P, i ≤ (J : ℤ)) → E.card + h ≤ P.card →
  ((k : ℤ) ∈ P → h = 0) →
  (¬ (x = 0 ∨ RowLimit x) → k ≤ maxHeight x ∧ ((k : ℤ) ∈ P → x + 1 - unit k ≤ b)) →
  x + 1 + unit k - y = 2 ^ h * (x + 1 + unit k - b) + mass E - value P → IsFusible y ∧ Good y := by
  apply Global.fusible_isWF.induction fx
  intro x fx ih k J h P E b y grid mesh real img upper yl yu box paid zero step eq
  by_cases head : x = 0 ∨ RowLimit x
  · have v0 := sub_pos.mpr upper
    have lo := sub_pos.mpr yu
    have hi := sub_le_comm.mp yl
    -- At a row head remove the offset 2⁻ᵏ on both sides.
    obtain ⟨P, E, box, paid, relation⟩ :
        ∃ (Q : Bits) (D : Multiset ℤ), (∀ n ∈ Q, n ≤ (J : ℤ)) ∧ D.card + h ≤ Q.card ∧
          x + 1 - y = 2 ^ h * (x + 1 - b) + mass D - value Q := by
      rcases h.eq_zero_or_pos with rfl | pos
      · exact ⟨P, E, box, paid, by linarith only [eq]⟩
      have fresh : (k : ℤ) ∉ P := fun bp => pos.ne (zero bp).symm
      refine ⟨insert (k : ℤ) P, ((k : ℤ) - h) ::ₘ E, by grind,
        by rw [Finset.card_insert_of_notMem fresh, Multiset.card_cons]; omega, ?_⟩
      simp [value, mass, fresh, DeficitSet.scale_unit, DeficitSet.unit_nat]
      unfold value mass at eq; linarith only [eq]
    obtain ⟨u, ju, tiny, top⟩ := band lo hi
    let k := u + 1
    have size : x + 1 - y ≤ 2 * unit k := by dsimp only [k]; linarith only [top, unit_succ u]
    have source_le := DeficitSet.rewrite_le box paid v0 hi relation
    rcases head with rfl | hx
    · refine ⟨?_, fun h => by linarith only [h, lo]⟩
      rcases top.eq_or_lt with tie | lt
      · convert Accumulation.add_one_sub_unit fx u using 1; linarith only [tie]
      obtain ⟨n, en⟩ := FiniteRow.below_one real (by linarith only [v0])
      obtain ⟨Q, bound, count, val⟩ := DeficitSet.append (P := P) (x := k)
        (fun i hi => by have := box i hi; omega)
      rw [DeficitSet.unit_nat] at val
      have one : 2 ^ h * (0 + 1 - b) + DeficitSet.mass E = DeficitSet.mass (((n : ℤ) - h) ::ₘ E) := by
        simp [en, DeficitSet.mass, DeficitSet.scale_unit, DeficitSet.unit_nat]
      have le := DeficitSet.rounding (h := 0) (A := ((n : ℤ) - h) ::ₘ E) bound (by simp; omega)
        (by linarith only [one, val, lt, unit_succ u, relation])
      rw [pow_zero] at le
      linarith only [le, one, val, tiny, relation]
    -- Round a witness below the limit down to the left endpoint of its cell.
    have lt := sub_lt_self x (unit_pos k)
    have g := onGrid_sub_unit (onGrid_mono grid ((mesh.trans ju).trans (Nat.le_succ _)))
    obtain ⟨v, fv, lv, hv⟩ := hx.limit _ lt
    have fp := grid_start_fusible_of_witness g fv lv.le (by simpa)
    refine @ih _ fp lt k k h P E b y g le_rfl real img (by linarith only [source_le, tiny])
      (by linarith only [size]) (by linarith only [tiny])
      (fun n hn => by have := box _ hn; omega) paid
      (fun hn => by have := box _ hn; omega) (fun hn => ⟨?_, fun f => by have := box _ f; omega⟩) ?_
    · have cap := Accumulation.row_le_limit (height_exact fp) hx.limit lt
      exact unit_strictAnti.le_iff_ge.mp (by linarith only [cap])
    · rwa [show x - unit k + 1 + unit k = x + 1 by ring]
  obtain ⟨bound, used⟩ := step head
  obtain ⟨e, fe, height, ep⟩ := predecessor fx head grid bound
  rw [height] at mesh zero used eq
  have btm : e < x := by linarith only [ep, unit_pos (maxHeight e + 1)]
  obtain ⟨d, jd, w, wl, wh, target, _, lift⟩ := reflect fe (y := y) mesh
    (by unfold monoPoint; linarith only [ep, yl]) (by linarith only [ep, yu])
  let k := maxHeight e
  let A := e + 1 + unit k
  rw [show x + 1 + unit (maxHeight e + 1) = A by dsimp [A, k]; linarith only [ep, unit_succ (maxHeight e)]] at eq
  -- Double both sets of digits. The new target digit d is fresh.
  let shift : ℤ ↪ ℤ := ⟨(· - 1), sub_left_injective⟩
  let D := E.map (· - 1)
  let Q := insert (d : ℤ) (P.map shift)
  have sm : ∀ n ∈ P.map shift, n < (d : ℤ) := by simp [shift]; grind
  have nd : (d : ℤ) ∉ P.map shift := fun hd => (sm _ hd).false
  have qb : ∀ n ∈ Q, n ≤ (d : ℤ) := by unfold Q; grind
  have rel : A - w = 2 ^ h * (2 * (A - b)) + mass D - value Q := by
    simp [Q, nd, D, Finset.sum_insert, shift, value, mass, DeficitSet.scale_unit, DeficitSet.unit_nat,
      Multiset.sum_map_mul_left, ← Finset.mul_sum]
    dsimp [mass, value] at eq
    change 2 * y = A + w - unit d at target
    linarith only [target, eq]
  have size : D.card + h + 1 ≤ Q.card := by simp [D, Q, nd]; omega
  have prior (f : (k : ℤ) ∈ Q) : h = 0 ∧ e + 1 ≤ b := by
    simp only [Q, Finset.mem_insert, shift, Finset.mem_map, Function.Embedding.coeFn_mk] at f
    have mem : ↑(maxHeight e + 1) ∈ P := by dsimp [k] at f; grind
    exact ⟨zero mem, by linarith only [used mem, ep]⟩
  apply lift
  have go {b : ℚ} {h : ℕ} {E : Multiset ℤ} := @ih _ fe btm k d h Q E b w
    (height_exact fe).representation.onGrid (by omega)
  rcases lt_or_ge b (e + 1) with below | inside
  · have fresh : (k : ℤ) ∉ Q := fun f => below.not_ge (prior f).2
    exact (go (E := D) (h := h + 1) real img below wl wh qb size
      (by simp [fresh]) (fun _ => ⟨le_rfl, by simp [fresh]⟩)
      (by rw [pow_succ]; change A - w = _ * (A - b) + _ - _; linarith only [rel])).1
  obtain ⟨c, kc, r, rl, rh, source, back, _⟩ := reflect fe (y := b) le_rfl
    (by rwa [monoPoint, add_sub_cancel_right]) (by linarith only [ep, upper])
  have rb := rh.le.trans inside
  refine (go (h := h) (E := ((c : ℤ) - h) ::ₘ D) (back (img _ le_rfl real))
    (fun _ h => img _ (h.trans rb)) rh wl wh qb (by rw [Multiset.card_cons]; omega)
    (fun f => (prior f).1) (fun _ => ⟨le_rfl, fun _ => ?_⟩) ?_).1
  · linarith only [rl, unit_anti (by omega : k ≤ c)]
  · rw [show 2 * (A - b) = A - r + unit c by unfold A k; linarith only [source], mul_add] at rel
    simp [mass, DeficitSet.scale_unit, DeficitSet.unit_nat] at rel ⊢
    dsimp [A] at rel; linarith only [rel]

end Coordinates.Prefix

/-! ## 7. The two-digit condition and the smaller operand

To decompose `a ~ b` we first reflect the target. Compare it to `b` or,
if they share a row, to a smaller point built from its right child.
Two digits in the deficit of `a` suffice in both cases.
-/

namespace Coordinates
open Binary TreeHeight Successors Accumulation
open DeficitSet (Bits value mass)
attribute [local irreducible] unit maxHeight

namespace TwoDigits

theorem pair {v : ℚ} (i j : ℕ) (eq : v = unit i + unit j) :
    ∃ f : Multiset ℤ, f.card ≤ 2 ∧ mass f = v := by
  exact ⟨(i : ℤ) ::ₘ (j : ℤ) ::ₘ 0, by simp, by simp [mass, DeficitSet.unit_nat, eq]⟩

/-- Two nested successor rows cover the interval below the upper endpoint.
Their indices give the two digits of the deficit. -/
theorem support {x a : ℚ} {B : ℕ} (lim : RowLimit x) (sharp : ExactHeightBound B x)
    (real : IsFusible a) (floor : x ≤ a) (cap : a ≤ x + 2 * unit B) :
    ∃ f : Multiset ℤ, f.card ≤ 2 ∧ mass f = x + 2 * unit B - a := by
  rcases cap.lt_or_eq with lt | rfl
  · obtain ⟨i, hi, lo, up⟩ := row_interval (by linarith only [floor] : x ≤ (x + a) / 2)
      (by linarith only [lt] : (x + a) / 2 < x + unit B)
    obtain ⟨j, _, eq⟩ := FiniteRow.row_below_limit (first_limits lim sharp hi).1 real
      (by linarith only [lo]) (by linarith only [up, unit_succ i])
    apply pair i j
    rw [eq]; ring
  · exact ⟨0, by simp, by simp [mass]⟩

end TwoDigits

/-- The deficit of the smaller input uses at most two digits. -/
theorem good_of_two_digits {e : ℚ} (en : IsFusible e) {k : ℕ} (height : maxHeight e = k)
    {a b : ℚ} (ha : IsFusible a) (hb : IsFusible b) (hv : |a - b| < 1)
    (lo : e + 1 ≤ fuse a b) (hi : fuse a b < e + 1 + unit (k + 1))
    (early : ∀ q < fuse a b, IsFusible q → Good q)
    (sup : ∃ N ≤ k, (N = k → (e = 0 ∨ RowLimit e) ∨ e + 1 - unit k ≤ b) ∧
      ∃ f : Multiset ℤ, f.card ≤ 2 ∧ mass f = e + unit k + unit N - a) :
    Good (fuse a b) := by
  subst k
  let k := maxHeight e
  have near : e < a := by unfold fuse at lo; linarith only [lo, (abs_lt.mp hv).1]
  obtain ⟨d, kd, w, wl, wh, target, _, lift⟩ := Prefix.reflect en (y := fuse a b) le_rfl
    (by rwa [monoPoint, add_sub_cancel_right]) hi
  have finish {r : ℚ} {N : ℕ} (rr : IsFusible r)
      (up : r < e + 1) (rb : r ≤ b)
      (nd : N < d) (used : N = k → (e = 0 ∨ RowLimit e) ∨ e + 1 - unit k ≤ r)
      (digits : ∃ E, Multiset.card E ≤ 2 ∧ mass E = r - w + unit N + unit d) : Good (fuse a b) := by
    obtain ⟨E, ec, eq⟩ := digits
    have fresh : (N : ℤ) ∉ ({(d : ℤ)} : Bits) := by simp; omega
    refine (lift ?_).2
    refine (Prefix.transfer en (k := k) (h := 0)
      (P := {(N : ℤ), (d : ℤ)}) (E := E)
      (height_exact en).representation.onGrid (by omega)
      rr (fun _ h => early _ ((h.trans rb).trans_lt (right_lt_fuse hv))) up
      wl wh (by simp; omega) (by rw [Finset.card_insert_of_notMem fresh, Finset.card_singleton]; omega)
      (fun _ => rfl) (fun hn => ⟨le_rfl, fun h => (used (by simp at h; omega)).resolve_left hn⟩) ?_).1
    simp [value, fresh, DeficitSet.unit_nat]; linarith only [eq]
  rw [fuse] at target
  rcases lt_or_ge b (e + 1) with below | inside
  · obtain ⟨N, nk, used, E, ec, ev⟩ := sup
    exact finish hb below le_rfl (N := N) (by omega) used
      ⟨E, ec, by linarith only [target, ev]⟩
  rw [fuse] at hi
  obtain ⟨l, kl, al⟩ := FiniteRow.row_below_limit (height_exact en) ha near.le
    (by linarith only [hi, inside, unit_succ (maxHeight e)])
  have small : k + 1 < d := by
    by_contra! le
    linarith only [target, inside, (gap_next en).2.2 _ ha near, wh, unit_anti le, unit_succ k]
  obtain ⟨c, ck, r, rl, rh, source, back, _⟩ := Prefix.reflect en (y := b) le_rfl
    (by rwa [monoPoint, add_sub_cancel_right]) ((right_lt_fuse hv).trans hi)
  have fr := en.join (back (early _ (right_lt_fuse hv) hb)) (by
    rw [abs_lt]; constructor <;> linarith only [rl, rh, unit_le_one c])
  refine finish fr ?_ ?_ small (by omega) (TwoDigits.pair l (c + 1) ?_)
  all_goals unfold fuse; linarith only [rh, inside, target, source, al, unit_succ k, unit_succ c]

end Coordinates

/-! At a first counterexample `a ~ b`, take `a ≤ b` with `a` minimal.
If the last limit `x ≤ a ~ b - 1` has height `B`, we will prove
`a ≤ x + 2 · 2⁻ᴮ`. The contrary assumptions are collected in `Overshoot`. -/

namespace Decomposition
open Binary TreeHeight Coordinates
attribute [local irreducible] unit maxHeight

structure Overshoot (x a b : ℚ) (B : ℕ) : Prop where
  limit : RowLimit x
  height : Successors.ExactHeightBound B x
  left : IsFusible a
  right : IsFusible b
  order : a ≤ b
  valid : |a - b| < 1
  minimal : ∀ y, IsFusible y → LeftInput (fuse a b) y → a ≤ y
  low : x + 1 ≤ fuse a b
  high : fuse a b < x + 1 + unit B
  earlier : ∀ y < fuse a b, IsFusible y → Good y
  bad : ¬ Good (fuse a b)
  far : x + 2 * unit B < a

variable {x a b : ℚ} {B : ℕ}

theorem Overshoot.below (C : Overshoot x a b B) : b < x + 1 := by
  have h := C.high
  dsimp only [fuse] at h
  linarith only [C.far, h]

end Decomposition

/-! ## 8. Following the larger child of the smaller operand

Descend through the canonical fusion of `a`, keeping its larger child at
each step. At depth `k`, changes to the current node `v` are scaled by
`2^(-k)` at the root. The map `project` records this change of coordinates.
Minimality prevents exchanges of descendants that decrease `a`.
-/

namespace Decomposition
open Binary TreeHeight Coordinates
attribute [local irreducible] unit maxHeight

variable {x a b v w s e p y : ℚ} {B k A T c : ℕ}

def project (a v : ℚ) (k : ℕ) (y : ℚ) : ℚ := a + (y - v) * unit k

theorem project_here (a y : ℚ) : project a a 0 y = y := by simp [project, unit]

theorem project_down (a u v y : ℚ) (k : ℕ) :
    project a v (k + 1) y = project a (fuse u v) k (fuse u y) := by
  rw [project, project, fuse, fuse, unit_succ]
  ring

private theorem increasing (a v : ℚ) (k : ℕ) : StrictMono (project a v k) := by
  intro y z lt
  exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right lt _) (unit_pos _)) _

/-- Reconstruct the root after changing any point along the path.
Only the single coarse grid of exponent B−1 matters. -/
structure Frame (a v : ℚ) (k B : ℕ) : Prop where
  real : IsFusible v
  below : v ≤ a
  realize : ∀ {y : ℚ}, v - 1 < y → y ≤ v → IsFusible y → IsFusible (project a v k y)
  coord : ∀ {j : ℕ} {y : ℚ}, OnGrid j y → j + k < B → OnGrid (B - 1) (project a v k y)

theorem Frame.start (real : IsFusible a) : Frame a a 0 B := by
  refine ⟨real, le_rfl, fun _ _ h => by rwa [project_here], ?_⟩
  intro j y g le
  rw [project_here]; exact onGrid_mono g (by omega)

/-! ## 9. Excluding a fine head by replacing the larger child

A shift of the smaller input changes the fusion by half the shift.
A rewrite at the next limit (§6) recovers the original fusion from the
smaller one and gives the required decomposition, contradicting minimality.

Minimality of the input excludes a family of replacements at every
depth. Follow the larger child until the head becomes fine.
Either the fixed input of b has a preimage, contradicting minimality,
or the last cell starts above b−1. In the latter case two digits suffice
to land strictly between x and its successor.
-/

private theorem mesh_twice (C : Overshoot x a b B) : unit (B - 1) = 2 * unit B :=
  unit_pred (by have := (C.limit.grid C.height).1; omega)

/-- Remove a nonempty coarse grid prefix, inserting one arbitrary digit.
At the next limit both the displacement and the grid width are halved. -/
private theorem shift_bound (C : Overshoot x a b B) {δ : ℚ} (pos : 0 < δ)
    (real : IsFusible (a - δ)) (gd : OnGrid (B - 1) (δ + unit T)) : a - δ ≤ b - 1 := by
  by_contra! room
  have valid : |a - δ - b| < 1 := abs_lt.mpr (by constructor <;> linarith only [room, C.order, pos])
  have fq := real.join C.right valid
  have lt : fuse (a - δ) b < fuse a b := by unfold fuse; linarith only [pos]
  have wide := (C.limit.grid C.height).1
  have grid : OnGrid B ((δ + unit T) / 2) := by
    rw [OnGrid, show B = B - 1 + 1 by omega, pow_succ,
      mul_comm ((2 : ℚ) ^ (B - 1)), ← mul_assoc, div_mul_cancel₀ _ two_ne_zero]
    exact gd
  obtain ⟨P, box, val⟩ := DeficitSet.digits grid (by have := unit_pos T; positivity)
  have full : P.Nonempty := Finset.nonempty_of_sum_ne_zero (val.trans_ne (by have := unit_pos T; positivity))
  have anchor := Accumulation.row_limit C.height
  apply C.bad
  refine (Prefix.transfer anchor.fusible (h := 0) (E := {((T + 1 : ℕ) : ℤ)})
    (onGrid_add_unit C.height.representation.onGrid) le_rfl fq (fun _ h => C.earlier _ (h.trans_lt lt))
    ?_ ?_ ?_ box (by simpa using Finset.card_pos.mpr full) (fun _ => rfl)
    (fun hn => (hn (.inr anchor)).elim) ?_).2
  · linarith only [lt, C.high]
  · linarith only [C.low]
  · linarith only [C.high]
  simp only [fuse, val, DeficitSet.mass, Multiset.map_singleton, Multiset.sum_singleton,
    DeficitSet.unit_nat, unit_succ]; ring

/-- In particular the gap from x to a cannot have this form. -/
private theorem Overshoot.off_grid (C : Overshoot x a b B)
    (ga : OnGrid (B - 1) (a + unit T)) : False := by
  have le := shift_bound C (show 0 < a - x by linarith only [C.far, unit_pos B])
    (by simpa using C.limit.fusible) (T := T)
    (by rw [sub_add_eq_add_sub]; exact onGrid_sub ga (C.limit.grid C.height).2)
  linarith only [C.below, le]

/-- Below one, the projected row ceiling is forbidden by the shift bound. -/
theorem Frame.large (F : Frame a v k B) (C : Overshoot x a b B) (fine : k < B) :
    1 ≤ v := by
  by_contra! small
  obtain ⟨n, vn⟩ := FiniteRow.below_one F.real small
  apply C.off_grid (T := n + k)
  convert F.coord (onGrid_add_one (onGrid_zero 0)) (by omega) using 1
  rw [project, vn, unit_add]; ring

/-- Translate a positive fusion so that its projected deficit falls less
than one mesh short of R. Each child supplies one greedy binary digit. -/
private theorem translate_drop {h R : ℚ} {K B : ℕ} (fh : IsFusible h) (pos : 0 < h)
    (room : K + 3 ≤ B) (lo : 0 < R) (hi : R < 4 * unit B) :
    ∃ y, IsFusible y ∧ h + 1 - 1 / 2 ≤ y ∧
      0 < R - (h + 1 - y) * unit K ∧ R - (h + 1 - y) * unit K < unit B := by
  have digit {r : ℚ} (pr : 0 < r) (ur : r ≤ R) :
      ∃ i, unit i ≤ 1 / 2 ∧ unit i * unit (K + 1) < r ∧ r ≤ 2 * (unit i * unit (K + 1)) := by
    obtain ⟨n, kn, a, b⟩ := band pr (show r ≤ unit (K + 1) by
      linarith only [unit_anti room, unit_succ (K + 2), unit_succ (K + 1), hi, ur])
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' kn
    refine ⟨i + 1, by rw [unit_succ]; linarith only [unit_le_one i], ?_⟩
    rw [← unit_add, Nat.succ_add]
    constructor <;> linarith only [a, b, unit_succ (i + (K + 1))]
  obtain ⟨i, si, li, ui⟩ := digit lo le_rfl
  obtain ⟨j, sj, lj, uj⟩ := digit (sub_pos.mpr li)
    (sub_le_self _ (mul_nonneg (unit_pos i).le (unit_pos _).le))
  have ji : unit j < unit i := lt_of_mul_lt_mul_right (by linarith only [ui, lj]) (unit_pos (K + 1)).le
  obtain ⟨a, fa, b, fb, ab, ok, rfl⟩ := children fh pos
  rw [unit_succ K] at li ui lj uj
  refine ⟨_, (Accumulation.add_one_sub_unit fa j).join (Accumulation.add_one_sub_unit fb i) ?_, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith only [ab, si, unit_pos j, ji, (abs_lt.mp ok).1]
  all_goals unfold fuse; linarith only [si, sj, unit_pos j, ji, li, ui, lj, uj, hi]

/-- A simultaneous change to both children at any earlier or equal index.
The displacement of the right child may not exceed the drop of the left one. -/
private def Rebuild (a w e : ℚ) (K c : ℕ) : Prop :=
  ∀ {y i}, maxHeight e ≤ i → unit c ≤ unit i → IsFusible y →
    w - 1 < y → y < e + 1 → y - w ≤ unit i - unit c →
    IsFusible (project a w K y - (unit i - unit c) * unit K)

/-- The projected lower endpoint is close to the reflection of a in x.
Change both children at the preceding index and apply the shift bound. -/
private theorem Rebuild.near {K : ℕ} (copy : Rebuild a w e K c)
    (C : Overshoot x a b B) (F : Frame a w K B) (tb : c + K < B)
    (lim : RowLimit e) (ce : maxHeight e + 1 ≤ c) (wl : e + 1 - unit c ≤ w) (wh : w < e + 1)
    (loc : project a w K (e - unit c + 1) = s) : a + s - 2 * x < 3 * unit B := by
  have ne := lim.fusible
  have ge := (height_exact ne).representation.onGrid
  have gh := onGrid_sub_unit (onGrid_mono ge (Nat.le_of_succ_le ce))
  have sg : OnGrid (B - 1) s := loc ▸ F.coord (onGrid_add_one gh) tb
  -- Round w upwards, then move its grid prefix to the preceding cell.
  have gx := (C.limit.grid C.height).2
  obtain ⟨j, pj⟩ := Nat.exists_eq_add_of_le' (show K ≤ B - 1 by omega)
  obtain ⟨r, gr, low, high⟩ := TreeHeight.round_up j w
  have gr' := F.coord gr (by omega)
  have gt := high.lt_of_ne fun eq => C.off_grid (onGrid_add_unit (by simpa [project, ← eq] using gr'))
  have head := onGrid_mono (onGrid_add_one ge) (show maxHeight e ≤ j by omega)
  obtain ⟨P, box, val⟩ := DeficitSet.digits (onGrid_sub head gr) (sub_nonneg.mpr
    (le_of_not_gt fun h => by linarith only [onGrid_mesh_le_sub head gr h, low, wh]))
  have fy := Prefix.transfer ne (J := j) (h := 0) (E := 0) (y := e + 1 - (r - w))
    (onGrid_mono ge (by omega)) le_rfl F.real
    (fun _ h => C.earlier _ ((h.trans F.below).trans_lt (left_lt_fuse C.valid)))
    wh (by linarith only [low]) (by linarith only [gt]) box (by simp) (fun _ => rfl)
    (fun hn => (hn (.inr lim)).elim) (by simp [val, DeficitSet.mass]; ring)
  have sep := unit_pred (by omega : 0 < c)
  have shifted := copy (i := c - 1) (by omega) (unit_anti (by omega)) fy.1
    (by linarith only [low, wh, unit_le_one j]) (by linarith only [gt]) (by linarith only [gt, wl, sep])
  have le := shift_bound C (sub_pos.mpr (show s < project a w K r by
    rw [← loc]; exact increasing _ _ _ (by linarith only [wl, gt]))) (by
    rw [sep] at shifted
    convert shifted using 1; rw [← loc]; dsimp only [project]; ring) (onGrid_add_unit (onGrid_sub gr' sg))
  have step := mul_lt_mul_of_pos_right low (unit_pos K)
  rw [sub_mul, ← unit_add, ← pj, mesh_twice C] at step
  rw [project] at le
  -- The rounded projection plus s minus 2x is on the double mesh.
  -- It is below six meshes, hence at most four.
  have sep := onGrid_mesh_le_sub
    (onGrid_add_unit (onGrid_add_unit (onGrid_sub gx (onGrid_sub sg gx)))) gr'
  rw [project] at sep
  have hi := C.high
  have width := mesh_twice C
  grind only [fuse]

/-- Minimality of a excludes this entire family of replacements,
independently of which node is later chosen in its fusion tree. -/
private theorem Overshoot.excluded (C : Overshoot x a b B) :
    ∃ u, IsFusible u ∧ b - 1 < u ∧ u < x ∧
      ∀ {W}, IsFusible W → W ≤ a → u < W → ¬ IsFusible (a - (W - u) / 2) := by
  have one : 1 ≤ b := by linarith only [one_le_of_limit C.limit, C.far, unit_pos B, C.order]
  obtain ⟨f, i, d, nf, fi, fd, dl, dh, be⟩ := C.earlier b (right_lt_fuse C.valid) C.right one
  obtain ⟨_, ok, lo, _⟩ := fusion_interval fi dl dh
  let u := fixed f i
  have fu := fixed_fusible nf (Nat.le_of_succ_le fi)
  have ux : u < x := by
    have top := Accumulation.row_le_limit (height_exact nf) C.limit.limit
      (by linarith only [monoPoint_ge fi, lo, be, C.below])
    unfold u fixed; linarith only [top, unit_pos i]
  have bu : b - 1 < u := by rw [be, fuse]; linarith only [(abs_lt.mp ok).1]
  refine ⟨u, fu, bu, ux, ?_⟩
  intro W real upper strict smaller
  have ab := C.order
  have lt : a - (W - u) / 2 < a := by linarith only [strict]
  refine lt.not_ge (C.minimal _ smaller ⟨_, real.join fd ?_, ?_, ?_, ?_⟩) <;> grind only [abs_lt, fuse]

/-- At the least reachable node either the fixed input of b has a
preimage or the cell starts above b−1. Rebuild the tree in each case. -/
theorem Overshoot.false (C : Overshoot x a b B) : False := by
  obtain ⟨u, fu, bu, ux, exclude⟩ := C.excluded
  let eligible (z : ℚ) := ∃ k, Frame a z k B ∧ k < B ∧
    ((∃ y, IsFusible y ∧ z - 1 < y ∧ y ≤ z ∧ u = project a z k y) ∨
     ∃ r A f, A + k < B ∧ b - 1 < r ∧ IsFusible f ∧ maxHeight f + 1 ≤ A ∧
       f + 1 - unit A ≤ z ∧ z < f + 1 ∧ project a z k (f - unit A + 1) = r ∧ Rebuild a z f k A)
  have root : eligible a := ⟨0, Frame.start C.left, by have := (C.limit.grid C.height).1; omega, .inl
    ⟨u, fu, (sub_le_sub_right C.order 1).trans_lt bu, by linarith only [ux, C.far, unit_pos B],
     (project_here ..).symm⟩⟩
  obtain ⟨z, fz, ⟨k, F, coarse, mem⟩, least⟩ := Global.least_fusible (P := eligible) ⟨a, C.left, root⟩
  obtain ⟨e, c, w, ne, ce, fw, wl, wh, eq⟩ :=
    C.earlier z (F.below.trans_lt (left_lt_fuse C.valid)) fz (F.large C coarse)
  obtain ⟨_, valid, start, finish⟩ := fusion_interval ce wl wh
  have vl := (monoPoint_ge ce).trans (start.trans_eq eq.symm)
  have lt : w < z := eq.symm ▸ right_lt_fuse valid
  -- The old left endpoint lies below the successor of e (after
  -- subtracting one). Their common grid gives a lower bound on the gap.
  have nested {f : ℚ} {A : ℕ} (nf : IsFusible f) (fc : maxHeight f + 1 ≤ A)
      (zl : f + 1 - unit A ≤ z) (zh : z < f + 1) :
      A ≤ c ∧ f - unit A ≤ e + unit (maxHeight e + 1) - unit (max A (maxHeight e + 1)) := by
    have edge := (gap_next ne).2.2 f nf (by linarith only [vl, zh])
    have g := onGrid_sub_unit (onGrid_mono (height_exact nf).representation.onGrid (Nat.le_of_succ_le fc))
    have next := (height_exact ne).advance.representation.onGrid
    rw [← eq, monoPoint] at finish
    refine ⟨le_of_not_gt fun h => by linarith only [unit_anti h, zl, finish, edge], ?_⟩
    have sep := onGrid_mesh_le_sub (onGrid_mono g (le_max_left _ _)) (onGrid_mono next (le_max_right _ _))
      (by linarith only [zl, finish, unit_pos (c + 1)])
    linarith only [sep]
  -- Both a descent and a change to an earlier index use this reconstruction.
  have copy : Rebuild a w e (k + 1) c := by
    intro y i gi ic fy yl yh cmp
    have fit := unit_anti gi
    have top := unit_le_one (maxHeight e)
    have pos := unit_pos c
    have real := (fixed_fusible ne gi).join fy (by grind only [abs_lt, fixed])
    convert F.realize ?_ ?_ real using 1
    · rw [eq, project, project, fuse, fuse, fixed, fixed, unit_succ]; ring
    all_goals grind only [fuse, fixed]
  have descend {y : ℚ} (fy : IsFusible y) (l : w - 1 < y) (h : y ≤ w) :
      IsFusible (project a w (k + 1) y) := by
    simpa using copy (Nat.le_of_succ_le ce) le_rfl fy l (h.trans_lt wh) (by simpa using h)
  -- For a coarser head the shift bound applies, so w is eligible too.
  have late : B ≤ maxHeight e + 1 + k := by
    by_contra! early
    let T := c + (k + 1)
    let s := project a w (k + 1) (e - unit c + 1)
    have base : project a z k (monoPoint e c) = s := by
      simp only [s, eq, project, monoPoint, fuse, fixed, unit_succ]; ring
    have tb : T < B := by
      by_contra! late
      have fit := unit_anti (by omega : B - 1 - (k + 1) ≤ c)
      have changed := copy (by omega) fit fw (by linarith) wh (by linarith only [fit])
      simp only [project, sub_self, zero_mul, add_zero, sub_mul, ← unit_add,
        Nat.sub_add_cancel (show k + 1 ≤ B - 1 by omega)] at changed
      have le := shift_bound C (sub_pos.mpr (unit_strictAnti (by omega))) changed (T := T)
        (by simp [OnGrid, unit, T])
      linarith only [le, mesh_twice C, C.far, C.below, unit_pos T]
    have next : Frame a w (k + 1) B := by
      refine ⟨fw, lt.le.trans F.below, fun l h fy => descend fy l h, ?_⟩
      intro j y g bound
      rw [project_down _ (fixed e c), ← eq]
      have gf := (fixed_height ne (Nat.le_of_succ_le ce)).representation.onGrid
      exact F.coord (onGrid_fuse (onGrid_mono gf (Nat.le_max_left _ j))
        (onGrid_mono g (Nat.le_max_right _ j))) (by omega)
    refine lt.not_ge (least w fw ⟨_, next, by omega, ?_⟩)
    by_cases su : b - 1 < s
    · exact .inr ⟨s, c, e, tb, su, ne, ce, wl, wh, rfl, copy⟩
    left
    obtain ⟨y, fy, _, yz, uy⟩ := mem.resolve_right (by
      rintro ⟨r, A, f, _, after, nf, fc, zl, zh, loc, _⟩
      obtain ⟨ac, le⟩ := nested nf fc zl zh
      have left : f - unit A + 1 ≤ monoPoint e c := by
        unfold monoPoint; linarith only [le, unit_anti (max_le ac ce)]
      exact su (after.trans_le (loc.symm.trans_le (((increasing ..).monotone left).trans_eq base))))
    have cut := (not_lt.mp su).trans bu.le
    have img := C.earlier y ((yz.trans F.below).trans_lt (left_lt_fuse C.valid)) fy
    have lo := (increasing a z k).le_iff_le.mp (base.trans_le (cut.trans_eq uy))
    obtain ⟨j, jl, _, yj, fj, _⟩ := decompose ne ce ⟨lo, yz.trans_lt (eq.trans_lt finish)⟩
    refine ⟨j, fj img, by linarith only [jl, wh, unit_anti ce, gap_le_half e], ?_, ?_⟩
    · rw [eq, yj] at yz; dsimp only [fuse] at yz; linarith only [yz]
    · rw [uy, yj, eq, project_down a (fixed e c)]
  -- Keep the fixed child. Replacing the larger child w by y lowers
  -- the root by half the difference of their projections.
  let W := project a z k w
  have wa : W ≤ a := by simpa [W, project] using (increasing a z k).monotone lt.le
  have bot : a - unit B ≤ W := by
    have small : z - w ≤ unit (maxHeight e + 1) := by rw [eq, fuse, fixed, unit_succ]; linarith only [wl]
    dsimp [W, project]
    linarith only [mul_le_mul_of_nonneg_right small (unit_pos k).le, unit_add (maxHeight e + 1) k, unit_anti late]
  have replace {y} (fy : IsFusible y) (low : z - 1 < y) (le : project a z k y ≤ W) :
      IsFusible W ∧ IsFusible (a - (W - project a z k y) / 2) := by
    have yw := (increasing ..).le_iff_le.mp le
    refine ⟨F.realize (low.trans_le yw) lt.le fw, ?_⟩
    convert descend fy (by linarith only [low, lt]) yw using 1
    dsimp only [W, project]; rw [unit_succ]; ring
  rcases mem with ⟨y, fy, low, _, uy⟩ | ⟨r, A, f, tb, after, nf, fc, zl, zh, loc, copies⟩
  · have more : u < W := by linarith only [ux, C.far, unit_pos B, bot]
    obtain ⟨fW, real⟩ := replace fy low (uy.symm.trans_le more.le)
    exact exclude fW wa more (uy ▸ real)
  -- The fine base e lies in the last interval before f.
  let h := f - unit A
  have ef : e < f := by linarith only [vl, zh]
  have gf := (height_exact nf).representation.onGrid
  have gh := onGrid_sub_unit (onGrid_mono gf (Nat.le_of_succ_le fc))
  have above : h ≤ e := by
    simpa only [max_eq_right (show A ≤ maxHeight e + 1 by omega), add_sub_cancel_right] using (nested nf fc zl zh).2
  have fh := grid_start_fusible_of_witness gh ne above (by linarith only [ef])
  have bound : f - 1 / 2 ≤ h := sub_le_sub_left ((unit_anti fc).trans (gap_le_half f)) _
  have lim := round_cell gf ne ((sub_lt_sub_left (unit_strictAnti fc) _).trans_le above) ef
  have near := Rebuild.near copies C F tb lim fc zl zh loc
  have wide := (lim.grid (height_exact nf)).1
  have lo := C.low
  rw [fuse] at lo
  obtain ⟨y, fy, yl, lower, upper⟩ := translate_drop fh (by linarith only [bound, one_le_of_limit lim])
    (show k + 3 ≤ B by omega)
    (show 0 < 2 * a - W + r - 2 * x by linarith only [lo, after, wa])
    (by linarith only [near, bot])
  rw [project] at loc
  have hi : 2 * a - W + project a z k y < 2 * x + unit B := by
    rw [project]; linarith only [loc, upper]
  obtain ⟨_, fa⟩ := replace fy (by linarith only [yl, bound, zh]) (by linarith only [hi, C.far, unit_pos B])
  have gt : x < a - (W - project a z k y) / 2 := by rw [project]; linarith only [loc, lower]
  linarith only [C.height.next.2.2 _ fa gt, hi, unit_succ B]

end Decomposition

/-! ## 10. Well-founded induction on fusible numbers

Apply §7 at the greatest fusible point at or below `z - 1`. For a positive
row head, §§8–9 supply the required bound on the smaller operand. On the
initial row, split at one and use the same two-digit lemma above one.
-/

namespace Decomposition
open Binary TreeHeight Coordinates
attribute [local irreducible] unit maxHeight

/-- Every fusible number at least one has a prescribed decomposition. -/
theorem all_good {q : ℚ} (fq : IsFusible q) : Good q := by
  apply Global.fusible_isWF.induction fq
  intro z fz ih
  have early (w : ℚ) (lt : w < z) (fw : IsFusible w) : Good w := ih w fw lt
  intro above
  obtain ⟨p, fp, head, le, cap⟩ := select_row (sub_nonneg.mpr above)
  let B := maxHeight p
  have lo : p + 1 ≤ z := by linarith only [le]
  have height := height_exact fp
  have top : z < p + 1 + unit B := by linarith only [cap]
  obtain ⟨k, hk, lower, upper⟩ := Accumulation.row_interval lo top
  obtain ⟨a, fa, ⟨b, fb, ab, hv, eq⟩, least⟩ := Global.least_fusible (children fz (by linarith only [above]))
  subst z
  by_contra bad
  have base := fixed_height fp hk
  have start : fixed p k + 1 = p + 1 + unit B - unit k := by unfold fixed B; ring
  refine bad (good_of_two_digits base.representation.fusible (height_eq base) fa fb hv
    (start.trans_le lower) (by linarith only [start, upper, unit_succ k]) early ?_ above)
  unfold fixed; rw [sub_add_cancel]
  rcases head with rfl | hp
  · simp only [B, height_eq Accumulation.zero_height, zero_add,
      show unit 0 = 1 by norm_num [unit], fuse] at top upper ⊢
    rcases lt_or_ge a 1 with small | big
    · obtain ⟨n, rfl⟩ := FiniteRow.below_one fa small
      exact ⟨0, Nat.zero_le _, by rintro rfl; left; left; norm_num [unit], TwoDigits.pair 0 n (by ring)⟩
    -- From 1 to 3/2 we use the same two rows, starting at height two.
    have hi : k ≠ 0 := by rintro rfl; norm_num [unit] at upper; linarith only [upper, ab, big]
    refine ⟨1, by omega, ?_, ?_⟩
    · rintro rfl; right; norm_num [unit]; linarith only [ab, big]
    have h1 := Accumulation.first_row_exact (onGrid_zero _) Accumulation.zero_height
    have l1 := Accumulation.row_limit Accumulation.zero_height
    norm_num [unit] at h1 l1
    convert TwoDigits.support l1 h1 fa big (by norm_num [unit]; linarith only [top, ab]) using 2
    norm_num [unit]
  -- A first counterexample forces the least smaller input into the two rows.
  have bound : a ≤ p + 2 * unit B := by
    by_contra! far
    exact Overshoot.false ⟨hp, height, fa, fb, ab,
      hv, least, lo, top, early, fun h => bad (h above), far⟩
  refine ⟨B, hk, by rintro rfl; simp [hp, B], ?_⟩
  rw [add_assoc, ← two_mul]
  have pa : p ≤ a := by dsimp only [fuse] at lo; linarith only [lo, (abs_lt.mp hv).1]
  exact TwoDigits.support hp height fa pa bound

end Decomposition

end FusibleNumber.Proof

/-! ## 11. The interval decomposition -/

namespace FusibleNumber
open Proof Proof.Binary Proof.Coordinates
attribute [local irreducible] maxHeight unit

public section

/-- If `x` is a fusible number and `y` is its successor, then the interval `[x + 1, y + 1)` can be
divided into intervals `[ℓₙ, ℓₙ₊₁)`, such that the fusible numbers in `[ℓₙ, ℓₙ₊₁)` are obtained by
fusing the `n + 1`st successor of `x` with a fusible number.
This formalization differs from Conjecture 7.1 in the paper in four ways:
(1) it is obtained from Conjecture 7.1 by plugging in `n + 1` into `n`, which simplifies the expressions
  and removes the need to assume `n ≥ 1`;
(2) the `n + 1`st successor `s^(n+1)(x)` is replaced by the explicit value `x + (2 - 1 / 2 ^ n) * m`;
(3) instead of defining `y` to be the successor of `x`, we assert that there is no fusible number
  strictly between `x` and `y`;
(4) instead of using `∃ z, IsFusible z ∧ q = s^(n+1)(x) ~ z` we use the value of `z` determined by the equality,
  namely `z = 2 * q - 1 - s^(n+1)(x)`, and it is easy to see `z ∈ [x + 1 - m / 2 ^ n, x + 1)` as required. -/
theorem conj_7_1 (x y q : ℚ) (n : ℕ) (fus_x : IsFusible x) (fus_y : IsFusible y) (lt : x < y)
    (nmem_Ioo : ∀ z, IsFusible z → z ∉ Set.Ioo x y) :
    let m := y - x
    let ℓ (n : ℕ) := y + 1 - m / 2 ^ n
    IsFusible q → q ∈ Set.Ico (ℓ n) (ℓ (n + 1)) → IsFusible (2 * q - 1 - x - (2 - 1 / 2 ^ n) * m) := by
  intro m ℓ fq hq
  have gap : m = unit (maxHeight x + 1) := by
    have step := gap_next fus_x
    exact sub_eq_iff_eq_add'.mpr (le_antisymm
      (le_of_not_gt fun h => nmem_Ioo _ step.1 ⟨step.2.1, h⟩) (step.2.2 _ fus_y lt))
  have row (i : ℕ) : ℓ i = monoPoint x (maxHeight x + 1 + i) := by
    rw [monoPoint, unit_add _ i, ← gap]
    simp only [ℓ, m, unit]; ring
  rw [row n, row (n + 1)] at hq
  obtain ⟨b, _, _, eq, read, _⟩ := decompose fus_x (Nat.le_add_right _ n) hq
  rw [eq, fuse, fixed, unit_add _ n, ← gap,
    show unit (maxHeight x) = 2 * m by rw [gap, unit_succ]; ring, unit]
  convert read (Decomposition.all_good fq) using 1; ring

end
end FusibleNumber
