module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Stokes, "On DR-semigroups satisfying
   the ample conditions", arXiv:2504.20397, https://arxiv.org/abs/2504.20397. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20397.DRSemigroup

/-!
# The Ample Conditions and Bideterministic Elements in DR-Semigroups

Left and right ample conditions, restriction semigroups, Stein's generalized ample conditions,
equality of the right and left natural partial orders (`≤_r = ≤_l`), commutativity of projections,
monotonicity of multiplication under the standard order, order-projection characterization of the
ample conditions, and the subsemigroup `B(S)` of bideterministic elements from Section 2 of
Tim Stokes, *On DR-semigroups satisfying the ample conditions* (`arXiv:2504.20397`).

## Main declarations

- `DRSemigroup.IsLeftAmple`, `DRSemigroup.IsRightAmple`, `DRSemigroup.IsAmple`,
  `DRSemigroup.IsLeftRestrictionSemigroup`, `DRSemigroup.IsRestrictionSemigroup`,
  `DRSemigroup.IsGenLeftAmple`, `DRSemigroup.IsGenRightAmple`, `DRSemigroup.IsGenAmple`.
- `DRSemigroup.IsAmple.isGenAmple`, `DRSemigroup.IsAmple.leR_iff_leL`,
  `DRSemigroup.IsAmple.projectionsCommute`, `DRSemigroup.standardOrder`,
  `DRSemigroup.IsAmple.mul_le_mul`.
- `DRSemigroup.isAmple_iff_leR_eq_leL_and_projectionsCommute`.
- `DRSemigroup.IsBideterministic`, `DRSemigroup.bideterministic`,
  `DRSemigroup.isAmple_iff_bideterministic_eq_univ`,
  `DRSemigroup.bideterministicSubsemigroup`, `DRSemigroup.drSemigroupSubsemigroup`,
  `DRSemigroup.isAmple_subsemigroup_bideterministic_of_closed`,
  `DRSemigroup.projectionsCommute_iff_projections_subset_bideterministic`,
  `DRSemigroup.bideterministicDRSemigroupOfCommute`,
  `DRSemigroup.isAmple_bideterministicDRSemigroupOfCommute`,
  `DRSemigroup.exists_bideterministic_closed_and_not_projectionsCommute`.

## Source correspondence

- `DRampleRev.tex` Section 2:
  - Ample conditions, restriction semigroups, and generalized ample conditions:
    `DRSemigroup.IsLeftAmple`, `DRSemigroup.IsRightAmple`, `DRSemigroup.IsAmple`,
    `DRSemigroup.IsLeftRestrictionSemigroup`, `DRSemigroup.IsRestrictionSemigroup`,
    `DRSemigroup.IsGenLeftAmple`, `DRSemigroup.IsGenRightAmple`, `DRSemigroup.IsGenAmple`.
  - Proposition `\ref{several}` (parts 1–4): `DRSemigroup.IsAmple.isGenAmple`,
    `DRSemigroup.IsAmple.leR_iff_leL`, `DRSemigroup.standardOrder`,
    `DRSemigroup.IsAmple.projectionsCommute`, `DRSemigroup.IsAmple.mul_le_mul`.
  - Proposition 2.2: `DRSemigroup.isAmple_iff_leR_eq_leL_and_projectionsCommute`.
  - Proposition 2.3: `DRSemigroup.bideterministicSubsemigroup`.
  - Proposition `\ref{BDS}`:
    `DRSemigroup.projectionsCommute_iff_projections_subset_bideterministic`,
    `DRSemigroup.bideterministicDRSemigroupOfCommute`,
    `DRSemigroup.isAmple_bideterministicDRSemigroupOfCommute`.
  - Closing remark (L256):
    `DRSemigroup.exists_bideterministic_closed_and_not_projectionsCommute`.
-/

public section

namespace Papers.arxiv_2504_20397

universe u

namespace DRSemigroup

/-- Left ample condition on a DR-semigroup: `x * e = D(x * e) * x` for all `x ∈ S, e ∈ D(S)`. -/
def IsLeftAmple (S : Type u) [DRSemigroup S] : Prop :=
  ∀ x : S, ∀ e ∈ projections S, x * e = dom (x * e) * x

/-- Right ample condition on a DR-semigroup: `e * x = x * R(e * x)` for all `x ∈ S, e ∈ D(S)`. -/
def IsRightAmple (S : Type u) [DRSemigroup S] : Prop :=
  ∀ x : S, ∀ e ∈ projections S, e * x = x * ran (e * x)

/-- Ample conditions on a DR-semigroup: both left and right ample conditions hold. -/
def IsAmple (S : Type u) [DRSemigroup S] : Prop :=
  IsLeftAmple S ∧ IsRightAmple S

/-- A *left restriction semigroup* is a DRC-semigroup satisfying the left ample condition. -/
def IsLeftRestrictionSemigroup (S : Type u) [DRSemigroup S] : Prop :=
  IsDRCSemigroup S ∧ IsLeftAmple S

/-- A *restriction semigroup* is a DRC-semigroup satisfying the ample conditions. -/
def IsRestrictionSemigroup (S : Type u) [DRSemigroup S] : Prop :=
  IsDRCSemigroup S ∧ IsAmple S

/-- Stein's generalized left ample condition: `D(R(D(xy)x)y) = R(D(xy)x)`. -/
def IsGenLeftAmple (S : Type u) [DRSemigroup S] : Prop :=
  ∀ x y : S, dom (ran (dom (x * y) * x) * y) = ran (dom (x * y) * x)

/-- Stein's generalized right ample condition: `R(x D(yR(xy))) = D(yR(xy))`. -/
def IsGenRightAmple (S : Type u) [DRSemigroup S] : Prop :=
  ∀ x y : S, ran (x * dom (y * ran (x * y))) = dom (y * ran (x * y))

/-- Stein's generalized ample conditions: both generalized left and right ample conditions. -/
def IsGenAmple (S : Type u) [DRSemigroup S] : Prop :=
  IsGenLeftAmple S ∧ IsGenRightAmple S

section AmpleProperties

variable {S : Type u} [DRSemigroup S]

lemma isLeftAmple_def :
    IsLeftAmple S = (∀ x : S, ∀ e ∈ projections S, x * e = dom (x * e) * x) := by rfl

@[simp, grind =]
lemma isLeftAmple_iff :
    IsLeftAmple S ↔ ∀ x : S, ∀ e ∈ projections S, x * e = dom (x * e) * x := by rfl

lemma isRightAmple_def :
    IsRightAmple S = (∀ x : S, ∀ e ∈ projections S, e * x = x * ran (e * x)) := by rfl

@[simp, grind =]
lemma isRightAmple_iff :
    IsRightAmple S ↔ ∀ x : S, ∀ e ∈ projections S, e * x = x * ran (e * x) := by rfl

lemma isAmple_def : IsAmple S = (IsLeftAmple S ∧ IsRightAmple S) := by rfl

@[simp, grind =]
lemma isAmple_iff : IsAmple S ↔ IsLeftAmple S ∧ IsRightAmple S := by rfl

lemma isLeftRestrictionSemigroup_def :
    IsLeftRestrictionSemigroup S = (IsDRCSemigroup S ∧ IsLeftAmple S) := by rfl

@[simp, grind =]
lemma isLeftRestrictionSemigroup_iff :
    IsLeftRestrictionSemigroup S ↔ IsDRCSemigroup S ∧ IsLeftAmple S := by rfl

lemma isRestrictionSemigroup_def :
    IsRestrictionSemigroup S = (IsDRCSemigroup S ∧ IsAmple S) := by rfl

@[simp, grind =]
lemma isRestrictionSemigroup_iff :
    IsRestrictionSemigroup S ↔ IsDRCSemigroup S ∧ IsAmple S := by rfl

lemma isGenLeftAmple_def :
    IsGenLeftAmple S =
      (∀ x y : S, dom (ran (dom (x * y) * x) * y) = ran (dom (x * y) * x)) := by rfl

@[simp, grind =]
lemma isGenLeftAmple_iff :
    IsGenLeftAmple S ↔
      ∀ x y : S, dom (ran (dom (x * y) * x) * y) = ran (dom (x * y) * x) := by rfl

lemma isGenRightAmple_def :
    IsGenRightAmple S =
      (∀ x y : S, ran (x * dom (y * ran (x * y))) = dom (y * ran (x * y))) := by rfl

@[simp, grind =]
lemma isGenRightAmple_iff :
    IsGenRightAmple S ↔
      ∀ x y : S, ran (x * dom (y * ran (x * y))) = dom (y * ran (x * y)) := by rfl

lemma isGenAmple_def : IsGenAmple S = (IsGenLeftAmple S ∧ IsGenRightAmple S) := by rfl

@[simp, grind =]
lemma isGenAmple_iff : IsGenAmple S ↔ IsGenLeftAmple S ∧ IsGenRightAmple S := by rfl

lemma isLeftAmple_iff_dom :
    IsLeftAmple S ↔ ∀ x y : S, x * dom y = dom (x * dom y) * x := by
  constructor
  · intro h x y
    exact isLeftAmple_iff.mp h x (dom y) (dom_mem_projections y)
  · intro h
    rw [isLeftAmple_iff]
    intro x e he
    rcases mem_projections_iff.mp he with ⟨y, rfl⟩
    exact h x y

lemma isRightAmple_iff_ran :
    IsRightAmple S ↔ ∀ x y : S, ran y * x = x * ran (ran y * x) := by
  constructor
  · intro h x y
    exact isRightAmple_iff.mp h x (ran y) (ran_mem_projections y)
  · intro h
    rw [isRightAmple_iff]
    intro x e he
    rw [← ran_eq_self_of_mem_projections he]
    exact h x e

lemma IsLeftAmple.mul_dom (h : IsLeftAmple S) (x y : S) :
    x * dom y = dom (x * dom y) * x :=
  isLeftAmple_iff.mp h x (dom y) (dom_mem_projections y)

lemma IsLeftAmple.mul_ran (h : IsLeftAmple S) (x y : S) :
    x * ran y = dom (x * ran y) * x :=
  isLeftAmple_iff.mp h x (ran y) (ran_mem_projections y)

lemma IsRightAmple.dom_mul (h : IsRightAmple S) (x y : S) :
    dom y * x = x * ran (dom y * x) :=
  isRightAmple_iff.mp h x (dom y) (dom_mem_projections y)

lemma IsRightAmple.ran_mul (h : IsRightAmple S) (x y : S) :
    ran y * x = x * ran (ran y * x) :=
  isRightAmple_iff.mp h x (ran y) (ran_mem_projections y)

/-- The right ample condition implies Stein's generalized right ample condition. -/
theorem IsRightAmple.isGenRightAmple (hr : IsRightAmple S) : IsGenRightAmple S := by
  rw [isGenRightAmple_iff]
  intro x y
  have aux : ∀ a b : S, ran (a * dom b) * (b * ran (a * b)) = b * ran (a * b) := by
    intro a b
    have hle : ProjLE (ran (a * b)) (ran (ran (a * dom b) * b)) := by
      have heq : a * b = (a * dom b) * b := by rw [mul_assoc, DRSemigroup.dom_mul]
      nth_rw 1 [heq]
      exact ran_mul_le_ran_ran_mul (a * dom b) b
    have hamp : ran (a * dom b) * b = b * ran (ran (a * dom b) * b) :=
      hr.ran_mul b (a * dom b)
    calc
      ran (a * dom b) * (b * ran (a * b))
          = (ran (a * dom b) * b) * ran (a * b) := (mul_assoc _ _ _).symm
      _ = (b * ran (ran (a * dom b) * b)) * ran (a * b) := congrArg (· * ran (a * b)) hamp
      _ = b * (ran (ran (a * dom b) * b) * ran (a * b)) := mul_assoc _ _ _
      _ = b * ran (a * b) := by rw [← projLE_eq_mul_symm hle]
  have hspec := aux x (y * ran (x * y))
  have hry : y * ran (x * y) * ran (x * (y * ran (x * y))) = y * ran (x * y) := by
    have heq : x * (y * ran (x * y)) = x * y := by rw [← mul_assoc, DRSemigroup.mul_ran]
    rw [heq, mul_assoc, ran_mul_ran]
  rw [hry] at hspec
  have h1 : ProjLE (dom (y * ran (x * y))) (ran (x * dom (y * ran (x * y)))) :=
    (dom_le_iff (ran_mem_projections _) _).mp hspec
  have h2 : ProjLE (ran (x * dom (y * ran (x * y)))) (dom (y * ran (x * y))) := by
    have h := ran_mul_le_ran x (dom (y * ran (x * y)))
    rwa [ran_dom] at h
  exact (projLE_antisymm h1 h2).symm

/-- The left ample condition implies Stein's generalized left ample condition. -/
theorem IsLeftAmple.isGenLeftAmple (hl : IsLeftAmple S) : IsGenLeftAmple S := by
  rw [isGenLeftAmple_iff]
  intro x y
  have aux : ∀ a b : S, (dom (a * b) * a) * dom (ran a * b) = dom (a * b) * a := by
    intro a b
    have hle : ProjLE (dom (a * b)) (dom (a * dom (ran a * b))) := by
      have heq : a * b = a * (ran a * b) := by rw [← mul_assoc, DRSemigroup.mul_ran]
      nth_rw 1 [heq]
      exact dom_mul_le_dom_mul_dom a (ran a * b)
    have hamp : a * dom (ran a * b) = dom (a * dom (ran a * b)) * a :=
      hl.mul_dom a (ran a * b)
    calc
      (dom (a * b) * a) * dom (ran a * b)
          = dom (a * b) * (a * dom (ran a * b)) := mul_assoc _ _ _
      _ = dom (a * b) * (dom (a * dom (ran a * b)) * a) := congrArg (dom (a * b) * ·) hamp
      _ = (dom (a * b) * dom (a * dom (ran a * b))) * a := (mul_assoc _ _ _).symm
      _ = dom (a * b) * a := by rw [← projLE_eq_mul hle]
  have hspec := aux (dom (x * y) * x) y
  have hdx : dom ((dom (x * y) * x) * y) * (dom (x * y) * x) = dom (x * y) * x := by
    have heq : (dom (x * y) * x) * y = x * y := by rw [mul_assoc, DRSemigroup.dom_mul]
    rw [heq, ← mul_assoc, dom_mul_dom]
  rw [hdx] at hspec
  have h1 : ProjLE (ran (dom (x * y) * x)) (dom (ran (dom (x * y) * x) * y)) :=
    (ran_le_iff (dom_mem_projections _) _).mp hspec
  have h2 : ProjLE (dom (ran (dom (x * y) * x) * y)) (ran (dom (x * y) * x)) := by
    have h := dom_mul_le_dom (ran (dom (x * y) * x)) y
    rwa [dom_ran] at h
  exact (projLE_antisymm h1 h2).symm

/-- If `S` satisfies the ample conditions, then `S` satisfies Stein's generalized ample
conditions. -/
theorem IsAmple.isGenAmple (h : IsAmple S) : IsGenAmple S :=
  isGenAmple_iff.mpr ⟨(isAmple_iff.mp h).1.isGenLeftAmple, (isAmple_iff.mp h).2.isGenRightAmple⟩

/-- Under the ample conditions, the right and left natural partial orders `≤_r` and `≤_l`
coincide. -/
theorem IsAmple.leR_iff_leL (h : IsAmple S) {x y : S} : leR x y ↔ leL x y := by
  rcases isAmple_iff.mp h with ⟨hl, hr⟩
  constructor
  · intro hxy
    have heq : x = y * ran (dom x * y) := by
      calc
        x = dom x * y := leR_eq_dom_mul hxy
        _ = y * ran (dom x * y) := hr.dom_mul y x
    exact leL_iff_exists.mpr ⟨ran (dom x * y), ran_mem_projections _, ran_mul_le_ran _ _, heq⟩
  · intro hxy
    have heq : x = dom (y * ran x) * y := by
      calc
        x = y * ran x := leL_eq_mul_ran hxy
        _ = dom (y * ran x) * y := hl.mul_ran y x
    exact leR_iff_exists.mpr ⟨dom (y * ran x), dom_mem_projections _, dom_mul_le_dom _ _, heq⟩

/-- Under the ample conditions, `D(S)` commutes. -/
theorem IsAmple.projectionsCommute (h : IsAmple S) : ProjectionsCommute S := by
  rcases isAmple_iff.mp h with ⟨hl, hr⟩
  rw [projectionsCommute_iff]
  intro e he f hf
  have hle_ef : e * f = dom (e * f) * e := isLeftAmple_iff.mp hl e f hf
  have hre_fe : f * e = e * ran (f * e) := isRightAmple_iff.mp hr e f hf
  have hef_eq_dom : e * f = dom (e * f) := by
    calc
      e * f = dom (e * f) * e := hle_ef
      _ = dom (e * f) * dom e := by rw [dom_eq_self_of_mem_projections he]
      _ = dom (e * f) := dom_mul_mul_dom e f
  have hfe_eq_ran : f * e = ran (f * e) := by
    calc
      f * e = e * ran (f * e) := hre_fe
      _ = ran e * ran (f * e) := by rw [ran_eq_self_of_mem_projections he]
      _ = ran (f * e) := ran_mul_ran_mul f e
  calc
    e * f = dom (e * f) * e := hle_ef
    _ = (e * f) * e := by rw [← hef_eq_dom]
    _ = e * (f * e) := mul_assoc e f e
    _ = e * ran (f * e) := by rw [← hfe_eq_ran]
    _ = f * e := hre_fe.symm

/-- Under the ample conditions, multiplication in `S` is monotonic with respect to `≤_r`
(the standard order). -/
theorem IsAmple.mul_le_mul (h : IsAmple S) {s₁ t₁ s₂ t₂ : S}
    (h1 : leR s₁ t₁) (h2 : leR s₂ t₂) : leR (s₁ * s₂) (t₁ * t₂) := by
  have hcomm := h.projectionsCommute
  have step1 : leR (s₁ * s₂) (t₁ * s₂) :=
    leR_mul_right_of_projectionsCommute hcomm h1 s₂
  have step2_L : leL (t₁ * s₂) (t₁ * t₂) :=
    leL_mul_left_of_projectionsCommute hcomm (h.leR_iff_leL.mp h2) t₁
  exact leR_trans step1 (h.leR_iff_leL.mpr step2_L)

/-- Characterization of the ample conditions: `IsAmple S` holds if and only if `≤_r` and `≤_l`
coincide and `D(S)` commutes. -/
theorem isAmple_iff_leR_eq_leL_and_projectionsCommute :
    IsAmple S ↔ (∀ x y : S, leR x y ↔ leL x y) ∧ ProjectionsCommute S := by
  constructor
  · intro h
    exact ⟨fun x y ↦ h.leR_iff_leL, h.projectionsCommute⟩
  · rintro ⟨heq, hcomm⟩
    rw [isAmple_iff, isLeftAmple_iff, isRightAmple_iff]
    refine ⟨?_, ?_⟩
    · intro s e he
      have hL : leL (s * e) s := mul_proj_leL_of_projectionsCommute hcomm he s
      exact leR_eq_dom_mul ((heq (s * e) s).mpr hL)
    · intro s e he
      have hR : leR (e * s) s := proj_mul_leR_of_projectionsCommute hcomm he s
      exact leL_eq_mul_ran ((heq (e * s) s).mp hR)

end AmpleProperties

/-- The *standard order* on a DR-semigroup satisfying the ample conditions, equal to both
`≤_r` and `≤_l`. -/
@[instance_reducible]
def standardOrder (S : Type u) [DRSemigroup S] (_h : IsAmple S) : PartialOrder S :=
  leRPartialOrder S

lemma standardOrder_le_iff {S : Type u} [DRSemigroup S] (h : IsAmple S) {x y : S} :
    @LE.le S (standardOrder S h).toLE x y ↔ leR x y :=
  leRPartialOrder_le_iff

lemma standardOrder_le_iff_leL {S : Type u} [DRSemigroup S] (h : IsAmple S) {x y : S} :
    @LE.le S (standardOrder S h).toLE x y ↔ leL x y :=
  (standardOrder_le_iff h).trans h.leR_iff_leL

/-! ### Bideterministic Elements `B(S)` -/

/-- An element `s ∈ S` is *bideterministic* if `s * e = D(s * e) * s` and `e * s = s * R(e * s)`
for every projection `e ∈ D(S)`. -/
def IsBideterministic {S : Type u} [DRSemigroup S] (s : S) : Prop :=
  ∀ e ∈ projections S, s * e = dom (s * e) * s ∧ e * s = s * ran (e * s)

/-- The subset `B(S)` of bideterministic elements of a DR-semigroup `S`. -/
def bideterministic (S : Type u) [DRSemigroup S] : Set S :=
  {s : S | IsBideterministic s}

section Bideterministic

variable {S : Type u} [DRSemigroup S]

lemma isBideterministic_def (s : S) :
    IsBideterministic s =
      (∀ e ∈ projections S, s * e = dom (s * e) * s ∧ e * s = s * ran (e * s)) := by rfl

@[simp, grind =]
lemma isBideterministic_iff {s : S} :
    IsBideterministic s ↔
      ∀ e ∈ projections S, s * e = dom (s * e) * s ∧ e * s = s * ran (e * s) := by rfl

lemma bideterministic_def :
    bideterministic S = {s : S | IsBideterministic s} := by rfl

@[simp, grind =]
lemma mem_bideterministic_iff {s : S} :
    s ∈ bideterministic S ↔ IsBideterministic s := by rfl

/-- Every element of `S` is bideterministic if and only if `S` satisfies the ample conditions. -/
theorem isAmple_iff_bideterministic_eq_univ :
    IsAmple S ↔ bideterministic S = Set.univ := by
  rw [Set.eq_univ_iff_forall, isAmple_iff, isLeftAmple_iff, isRightAmple_iff]
  constructor
  · rintro ⟨hl, hr⟩ s
    rw [mem_bideterministic_iff, isBideterministic_iff]
    exact fun e he ↦ ⟨hl s e he, hr s e he⟩
  · intro hall
    refine ⟨?_, ?_⟩
    · intro s e he
      exact (isBideterministic_iff.mp (mem_bideterministic_iff.mp (hall s)) e he).1
    · intro s e he
      exact (isBideterministic_iff.mp (mem_bideterministic_iff.mp (hall s)) e he).2

/-- Product of two bideterministic elements is bideterministic. -/
theorem IsBideterministic.mul {a b : S} (ha : IsBideterministic a) (hb : IsBideterministic b) :
    IsBideterministic (a * b) := by
  rw [isBideterministic_iff] at ha hb ⊢
  intro e he
  have hbe : b * e = dom (b * e) * b := (hb e he).1
  have hadbe : a * dom (b * e) = dom (a * dom (b * e)) * a :=
    (ha (dom (b * e)) (dom_mem_projections _)).1
  have hea : e * a = a * ran (e * a) := (ha e he).2
  have hbrea : ran (e * a) * b = b * ran (ran (e * a) * b) :=
    (hb (ran (e * a)) (ran_mem_projections _)).2
  refine ⟨?_, ?_⟩
  · have h1 : (a * b) * e = dom (a * dom (b * e)) * (a * b) := by
      calc
        (a * b) * e = a * (b * e) := mul_assoc a b e
        _ = a * (dom (b * e) * b) := congrArg (a * ·) hbe
        _ = (a * dom (b * e)) * b := (mul_assoc a _ b).symm
        _ = (dom (a * dom (b * e)) * a) * b := congrArg (· * b) hadbe
        _ = dom (a * dom (b * e)) * (a * b) := mul_assoc _ a b
    have hle : ProjLE (dom ((a * b) * e)) (dom (a * dom (b * e))) := by
      have heq : (a * b) * e = a * (b * e) := mul_assoc a b e
      nth_rw 1 [heq]
      exact dom_mul_le_dom_mul_dom a (b * e)
    calc
      (a * b) * e = dom ((a * b) * e) * ((a * b) * e) := (DRSemigroup.dom_mul _).symm
      _ = dom ((a * b) * e) * (dom (a * dom (b * e)) * (a * b)) :=
        congrArg (dom ((a * b) * e) * ·) h1
      _ = (dom ((a * b) * e) * dom (a * dom (b * e))) * (a * b) := (mul_assoc _ _ _).symm
      _ = dom ((a * b) * e) * (a * b) := by rw [← projLE_eq_mul hle]
  · have h1 : e * (a * b) = (a * b) * ran (ran (e * a) * b) := by
      calc
        e * (a * b) = (e * a) * b := (mul_assoc e a b).symm
        _ = (a * ran (e * a)) * b := congrArg (· * b) hea
        _ = a * (ran (e * a) * b) := mul_assoc a _ b
        _ = a * (b * ran (ran (e * a) * b)) := congrArg (a * ·) hbrea
        _ = (a * b) * ran (ran (e * a) * b) := (mul_assoc a b _).symm
    have hle : ProjLE (ran (e * (a * b))) (ran (ran (e * a) * b)) := by
      have heq : e * (a * b) = (e * a) * b := (mul_assoc e a b).symm
      nth_rw 1 [heq]
      exact ran_mul_le_ran_ran_mul (e * a) b
    calc
      e * (a * b) = (e * (a * b)) * ran (e * (a * b)) := (DRSemigroup.mul_ran _).symm
      _ = ((a * b) * ran (ran (e * a) * b)) * ran (e * (a * b)) :=
        congrArg (· * ran (e * (a * b))) h1
      _ = (a * b) * (ran (ran (e * a) * b) * ran (e * (a * b))) := mul_assoc _ _ _
      _ = (a * b) * ran (e * (a * b)) := by rw [← projLE_eq_mul_symm hle]

end Bideterministic

/-- The bideterministic elements `B(S)` form a subsemigroup of `S`. -/
def bideterministicSubsemigroup (S : Type u) [DRSemigroup S] : Subsemigroup S where
  carrier := bideterministic S
  mul_mem' ha hb :=
    mem_bideterministic_iff.mpr ((mem_bideterministic_iff.mp ha).mul
      (mem_bideterministic_iff.mp hb))

section Bideterministic

variable {S : Type u} [DRSemigroup S]

@[simp]
lemma mem_bideterministicSubsemigroup_iff {s : S} :
    s ∈ bideterministicSubsemigroup S ↔ IsBideterministic s := by rfl

/-- Induced `DRSemigroup` structure on any subsemigroup `T` of `S` closed under `D` and `R`. -/
@[instance_reducible]
def drSemigroupSubsemigroup (T : Subsemigroup S)
    (hdom : ∀ x ∈ T, dom x ∈ T) (hran : ∀ x ∈ T, ran x ∈ T) : DRSemigroup T where
  dom x := ⟨dom x.1, hdom x.1 x.2⟩
  ran x := ⟨ran x.1, hran x.1 x.2⟩
  dom_mul x := Subtype.ext (dom_mul x.1)
  mul_ran x := Subtype.ext (mul_ran x.1)
  ran_dom x := Subtype.ext (ran_dom x.1)
  dom_ran x := Subtype.ext (dom_ran x.1)
  dom_mul_dom_mul x y := Subtype.ext (dom_mul_dom_mul x.1 y.1)
  dom_mul_mul_dom x y := Subtype.ext (dom_mul_mul_dom x.1 y.1)
  ran_mul_ran_mul x y := Subtype.ext (ran_mul_ran_mul x.1 y.1)
  ran_mul_mul_ran x y := Subtype.ext (ran_mul_mul_ran x.1 y.1)

/-- Canonical inclusion `DRHom` of a `D, R`-closed subsemigroup into `S`. -/
def subsemigroupInclusionDRHom (T : Subsemigroup S)
    (hdom : ∀ x ∈ T, dom x ∈ T) (hran : ∀ x ∈ T, ran x ∈ T) :
    @DRHom T S (drSemigroupSubsemigroup T hdom hran) _ :=
  let _ := drSemigroupSubsemigroup T hdom hran
  { toFun := fun x ↦ x.1
    map_mul' := fun _ _ ↦ rfl
    map_dom' := fun _ ↦ rfl
    map_ran' := fun _ ↦ rfl }

@[simp]
lemma drSemigroupSubsemigroup_dom_coe (T : Subsemigroup S)
    (hdom : ∀ x ∈ T, dom x ∈ T) (hran : ∀ x ∈ T, ran x ∈ T) (x : T) :
    (@dom T (drSemigroupSubsemigroup T hdom hran) x).1 = dom x.1 := by rfl

@[simp]
lemma drSemigroupSubsemigroup_ran_coe (T : Subsemigroup S)
    (hdom : ∀ x ∈ T, dom x ∈ T) (hran : ∀ x ∈ T, ran x ∈ T) (x : T) :
    (@ran T (drSemigroupSubsemigroup T hdom hran) x).1 = ran x.1 := by rfl

@[simp]
lemma subsemigroupInclusionDRHom_apply (T : Subsemigroup S)
    (hdom : ∀ x ∈ T, dom x ∈ T) (hran : ∀ x ∈ T, ran x ∈ T) (x : T) :
    subsemigroupInclusionDRHom T hdom hran x = x.1 := by rfl

/-- If `B(S)` is closed under `D` and `R`, then `B(S)` is a DR-subsemigroup satisfying
the ample conditions. -/
theorem isAmple_subsemigroup_bideterministic_of_closed
    (hdom : ∀ x ∈ bideterministicSubsemigroup S, dom x ∈ bideterministicSubsemigroup S)
    (hran : ∀ x ∈ bideterministicSubsemigroup S, ran x ∈ bideterministicSubsemigroup S) :
    @IsAmple (bideterministicSubsemigroup S)
      (drSemigroupSubsemigroup (bideterministicSubsemigroup S) hdom hran) := by
  let _ := drSemigroupSubsemigroup (bideterministicSubsemigroup S) hdom hran
  rw [isAmple_iff, isLeftAmple_iff, isRightAmple_iff]
  refine ⟨?_, ?_⟩
  · intro x e he
    rcases mem_projections_iff.mp he with ⟨y, rfl⟩
    have hx := isBideterministic_iff.mp (mem_bideterministicSubsemigroup_iff.mp x.2)
    exact Subtype.ext ((hx (dom y.1) (dom_mem_projections y.1)).1)
  · intro x e he
    rcases mem_projections_iff.mp he with ⟨y, rfl⟩
    have hx := isBideterministic_iff.mp (mem_bideterministicSubsemigroup_iff.mp x.2)
    exact Subtype.ext ((hx (dom y.1) (dom_mem_projections y.1)).2)

/-- `D(S)` commutes if and only if `D(S) ⊆ B(S)`. -/
theorem projectionsCommute_iff_projections_subset_bideterministic :
    ProjectionsCommute S ↔ projections S ⊆ bideterministic S := by
  constructor
  · intro hcomm e he
    rw [mem_bideterministic_iff, isBideterministic_iff]
    intro f hf
    have hef_dom : dom (e * f) = e * f := dom_mul_eq_of_projectionsCommute hcomm he hf
    have hfe_ran : ran (f * e) = f * e := ran_mul_eq_of_projectionsCommute hcomm hf he
    have hc1 : e * f = f * e := projectionsCommute_iff.mp hcomm e he f hf
    refine ⟨?_, ?_⟩
    · calc
        e * f = f * e := hc1
        _ = f * (e * e) := by rw [mul_self_of_mem_projections he]
        _ = (f * e) * e := (mul_assoc f e e).symm
        _ = (e * f) * e := by rw [hc1]
        _ = dom (e * f) * e := by rw [hef_dom]
    · calc
        f * e = e * f := hc1.symm
        _ = (e * e) * f := by rw [mul_self_of_mem_projections he]
        _ = e * (e * f) := mul_assoc e e f
        _ = e * (f * e) := by rw [hc1]
        _ = e * ran (f * e) := by rw [hfe_ran]
  · intro hsub
    rw [projectionsCommute_iff]
    intro e he f hf
    have heB := isBideterministic_iff.mp (mem_bideterministic_iff.mp (hsub he))
    have hle_ef : e * f = dom (e * f) * e := (heB f hf).1
    have hre_fe : f * e = e * ran (f * e) := (heB f hf).2
    have hef_eq_dom : e * f = dom (e * f) := by
      calc
        e * f = dom (e * f) * e := hle_ef
        _ = dom (e * f) * dom e := by rw [dom_eq_self_of_mem_projections he]
        _ = dom (e * f) := dom_mul_mul_dom e f
    have hfe_eq_ran : f * e = ran (f * e) := by
      calc
        f * e = e * ran (f * e) := hre_fe
        _ = ran e * ran (f * e) := by rw [ran_eq_self_of_mem_projections he]
        _ = ran (f * e) := ran_mul_ran_mul f e
    calc
      e * f = dom (e * f) * e := hle_ef
      _ = (e * f) * e := by rw [← hef_eq_dom]
      _ = e * (f * e) := mul_assoc e f e
      _ = e * ran (f * e) := by rw [← hfe_eq_ran]
      _ = f * e := hre_fe.symm

/-- When `D(S)` commutes, `B(S)` carries a canonical `DRSemigroup` structure. -/
@[instance_reducible]
def bideterministicDRSemigroupOfCommute (hcomm : ProjectionsCommute S) :
    DRSemigroup (bideterministicSubsemigroup S) :=
  drSemigroupSubsemigroup (bideterministicSubsemigroup S)
    (fun x _ ↦
      projectionsCommute_iff_projections_subset_bideterministic.mp hcomm (dom_mem_projections x))
    (fun x _ ↦
      projectionsCommute_iff_projections_subset_bideterministic.mp hcomm (ran_mem_projections x))

/-- When `D(S)` commutes, the DR-subsemigroup `B(S)` satisfies the ample conditions. -/
theorem isAmple_bideterministicDRSemigroupOfCommute (hcomm : ProjectionsCommute S) :
    @IsAmple (bideterministicSubsemigroup S) (bideterministicDRSemigroupOfCommute hcomm) :=
  isAmple_subsemigroup_bideterministic_of_closed _ _

end Bideterministic

/-! ### Non-equivalence of `D, R`-closure of `B(S)` and Commutativity of `D(S)` -/

/-- The `2 × 2` rectangular band `Bool × Bool` with adjoined zero (`Option (Bool × Bool)`),
equipped with `D(some (i, j)) = some (i, i)` and `R(some (i, j)) = some (j, j)`. Its
bideterministic elements are `B(S) = {none}` (closed under `D` and `R`), while its projections
`D(S) = {none, some (true, true), some (false, false)}` do not commute. -/
@[instance_reducible]
private def rectBandWithZeroDR : DRSemigroup (Option (Bool × Bool)) where
  mul x y :=
    match x, y with
    | some (i, _), some (_, l) => some (i, l)
    | _, _ => none
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  dom x :=
    match x with
    | some (i, _) => some (i, i)
    | none => none
  ran x :=
    match x with
    | some (_, j) => some (j, j)
    | none => none
  dom_mul x := by cases x <;> rfl
  mul_ran x := by cases x <;> rfl
  ran_dom x := by cases x <;> rfl
  dom_ran x := by cases x <;> rfl
  dom_mul_dom_mul x y := by cases x <;> cases y <;> rfl
  dom_mul_mul_dom x y := by cases x <;> cases y <;> rfl
  ran_mul_ran_mul x y := by cases x <;> cases y <;> rfl
  ran_mul_mul_ran x y := by cases x <;> cases y <;> rfl

/-- Finite 5-element DR-semigroup (`2 × 2` rectangular band with adjoined zero) witnessing that
`B(S)` can be nonempty and closed under `D` and `R` (`B(S) = {0}`) without `D(S)` commuting. -/
theorem exists_bideterministic_closed_and_not_projectionsCommute :
    ∃ (S : Type) (inst : DRSemigroup S),
      (@bideterministic S inst).Nonempty ∧
      (∀ s ∈ @bideterministic S inst, @dom S inst s ∈ @bideterministic S inst ∧
        @ran S inst s ∈ @bideterministic S inst) ∧
      ¬ @ProjectionsCommute S inst := by
  refine ⟨Option (Bool × Bool), rectBandWithZeroDR, ?_, ?_, ?_⟩
  · let _ := rectBandWithZeroDR
    refine ⟨none, ?_⟩
    rw [mem_bideterministic_iff, isBideterministic_iff]
    intro e he
    rcases mem_projections_iff.mp he with ⟨y, rfl⟩
    cases y <;> exact ⟨rfl, rfl⟩
  · let _ := rectBandWithZeroDR
    have hnone : (none : Option (Bool × Bool)) ∈ bideterministic (Option (Bool × Bool)) := by
      rw [mem_bideterministic_iff, isBideterministic_iff]
      intro e he
      rcases mem_projections_iff.mp he with ⟨y, rfl⟩
      cases y <;> exact ⟨rfl, rfl⟩
    intro s hs
    rw [mem_bideterministic_iff, isBideterministic_iff] at hs
    cases s with
    | none => exact ⟨hnone, hnone⟩
    | some p =>
      exfalso
      rcases p with ⟨i, j⟩
      have h := (hs (some (!j, !j)) (mem_projections_iff.mpr ⟨some (!j, !j), rfl⟩)).1
      cases i <;> cases j <;> exact absurd h (by decide)
  · let _ := rectBandWithZeroDR
    intro hcomm
    have h := projectionsCommute_iff.mp hcomm
      (some (true, true)) (mem_projections_iff.mpr ⟨some (true, true), rfl⟩)
      (some (false, false)) (mem_projections_iff.mpr ⟨some (false, false), rfl⟩)
    exact absurd h (by decide)

end DRSemigroup

end Papers.arxiv_2504_20397
