module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronick Arutyunov, Oleg Muravev,
   "Description of the structure of DG--algebras via characters on a groupoid",
   arXiv:2503.21784, https://arxiv.org/abs/2503.21784, DOI: https://doi.org/10.46298/cm.15775.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MonoidAlgebra.SplitAbelian
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Basic
public import TauCeti.CategoryTheory.Groupoid.Torsor

/-!
# Graded Group Algebras and the Signed Conjugacy-Action Groupoid

This module formalizes Section 2.1 (up to Proposition 2.4) of Arutyunov and Muravev,
*"Description of the structure of DG--algebras via characters on a groupoid"*
(`arXiv:2503.21784v6`, `cimart.tex`):
internal `ℤ`-gradings `gradeByDeg K deg` on `MonoidAlgebra K G`, the signed conjugacy-action
groupoid `GammaObj deg` and its equivalence with `ActionCategory (SignedGroup G) (GammaObj deg)`,
loop characterization via even degree and `Subgroup.centralizer`, coproduct decomposition into
connected-component subgroupoids, and free-transitive left and right vertex-group actions.

## Main declarations

- `Papers.«arxiv-2503.21784».degVal`, `Papers.«arxiv-2503.21784».gradeByDeg`,
  `Papers.«arxiv-2503.21784».instGradedAlgebraGradeByDeg`,
  `Papers.«arxiv-2503.21784».isInternal_gradeByDeg`
- `Papers.«arxiv-2503.21784».SignedGroup`, `Papers.«arxiv-2503.21784».GammaObj`,
  `Papers.«arxiv-2503.21784».GammaHom`, `Papers.«arxiv-2503.21784».instGroupoidGammaObj`,
  `Papers.«arxiv-2503.21784».gammaHomOfPair`, `Papers.«arxiv-2503.21784».nonempty_gammaHom_iff`,
  `Papers.«arxiv-2503.21784».gammaEquivActionCategory`
- `Papers.«arxiv-2503.21784».gammaHom_loop_iff`, `Papers.«arxiv-2503.21784».loop_characterization`,
  `Papers.«arxiv-2503.21784».mkLoop`, `Papers.«arxiv-2503.21784».GammaComponent`,
  `Papers.«arxiv-2503.21784».gammaEquivSigmaComponents`,
  `Papers.«arxiv-2503.21784».existsUnique_left_loop_comp`,
  `Papers.«arxiv-2503.21784».existsUnique_right_loop_comp`,
  `Papers.«arxiv-2503.21784».GammaLeftHom`, `Papers.«arxiv-2503.21784».instTorsorGammaLeftHom`,
  `Papers.«arxiv-2503.21784».gammaHomTorsorRight`

## Source correspondence

- Definition 2.1, Definition 2.2, and Section 2.1: `degVal`, `gradeByDeg`,
  `instGradedAlgebraGradeByDeg`, `isInternal_gradeByDeg`, `SignedGroup`, `GammaObj`, `GammaHom`.
- Proposition 2.3: `instGroupoidGammaObj`, `nonempty_gammaHom_iff`,
  `gammaEquivActionCategory`.
- Proposition 2.4(1)–(3): `mem_stabilizer_gammaObj_iff`, `gammaHom_loop_iff`,
  `loop_characterization`, `mkLoop`, `mem_orbit_gammaObj_iff`, `GammaComponent`,
  `gammaEquivSigmaComponents`, `existsUnique_left_loop_comp`, `existsUnique_right_loop_comp`,
  `GammaLeftHom`, `instTorsorGammaLeftHom`, `gammaHomTorsorRight`.
-/

public section

open DirectSum CategoryTheory MonoidAlgebra

namespace Papers.arxiv_2503_21784

/-! ### 1. Integer grading on a group algebra -/

section Grading
variable {K : Type*} [CommRing K] {G : Type*} [Group G]

/-- Integer degree assigned to a group element `g : G` by `deg : G →* Multiplicative ℤ`. -/
@[expose] def degVal (deg : G →* Multiplicative ℤ) (g : G) : ℤ := Multiplicative.toAdd (deg g)
theorem degVal_def (deg : G →* Multiplicative ℤ) (g : G) :
    degVal deg g = Multiplicative.toAdd (deg g) := by rfl
@[simp, grind =] theorem degVal_one (deg : G →* Multiplicative ℤ) : degVal deg 1 = 0 :=
  congrArg Multiplicative.toAdd (map_one deg)
@[simp, grind =] theorem degVal_mul (deg : G →* Multiplicative ℤ) (g h : G) :
    degVal deg (g * h) = degVal deg g + degVal deg h := by simp [degVal]
@[simp, grind =] theorem degVal_inv (deg : G →* Multiplicative ℤ) (g : G) :
    degVal deg g⁻¹ = -degVal deg g := by simp [degVal]

variable (K) in
/-- Internal `ℤ`-grading of `MonoidAlgebra K G` along `deg : G →* Multiplicative ℤ`. -/
def gradeByDeg (deg : G →* Multiplicative ℤ) (i : ℤ) : Submodule K (MonoidAlgebra K G) :=
  MonoidAlgebra.gradeBy K (degVal deg) i
theorem gradeByDeg_def (deg : G →* Multiplicative ℤ) (i : ℤ) :
    gradeByDeg K deg i = MonoidAlgebra.gradeBy K (degVal deg) i := by rfl
@[simp, grind =] theorem mem_gradeByDeg_iff (deg : G →* Multiplicative ℤ) (i : ℤ)
    (x : MonoidAlgebra K G) : x ∈ gradeByDeg K deg i ↔ ∀ g ∈ x.coeff.support, degVal deg g = i :=
  MonoidAlgebra.mem_gradeBy_iff K (degVal deg) i x
theorem single_mem_gradeByDeg (deg : G →* Multiplicative ℤ) (g : G) (r : K) :
    single g r ∈ gradeByDeg K deg (degVal deg g) := single_mem_gradeBy (degVal deg) g r
theorem single_mem_gradeByDeg_of_eq (deg : G →* Multiplicative ℤ) {g : G} {i : ℤ}
    (h : degVal deg g = i) (r : K) : single g r ∈ gradeByDeg K deg i :=
  h ▸ single_mem_gradeByDeg deg g r

/-- Multiplicative graded monoid instance for `gradeByDeg K deg`. -/
instance instGradedMonoidGradeByDeg (deg : G →* Multiplicative ℤ) :
    SetLike.GradedMonoid (gradeByDeg K deg) where
  one_mem m h := by
    rw [MonoidAlgebra.one_def] at h
    exact (Finset.mem_singleton.mp (Finsupp.support_single_subset h)) ▸ degVal_one deg
  mul_mem _ _ a b ha hb _ hc := by
    classical
    obtain ⟨ma, hma, mb, hmb, rfl⟩ := Finset.mem_mul.mp (support_coeff_mul_subset a b hc)
    exact (degVal_mul deg ma mb).trans (congrArg₂ (· + ·) (ha ma hma) (hb mb hmb))

/-- Canonical decomposition `K`-algebra homomorphism for `gradeByDeg K deg`. -/
noncomputable def gradeByDegDecompose (deg : G →* Multiplicative ℤ) :
    MonoidAlgebra K G →ₐ[K] ⨁ i : ℤ, gradeByDeg K deg i :=
  MonoidAlgebra.lift K _ G {
    toFun g := DirectSum.of (fun i ↦ gradeByDeg K deg i) (degVal deg g)
      ⟨single g 1, single_mem_gradeByDeg deg g 1⟩
    map_one' := DirectSum.of_eq_of_gradedMonoid_eq
      (Sigma.subtype_ext (degVal_one deg) MonoidAlgebra.one_def.symm)
    map_mul' g₁ g₂ := by
      rw [DirectSum.of_mul_of]
      refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (degVal_mul deg g₁ g₂) ?_)
      change single (g₁ * g₂) (1 : K) = single g₁ 1 * single g₂ 1; rw [single_mul_single, one_mul] }

@[simp] theorem gradeByDegDecompose_single (deg : G →* Multiplicative ℤ) (g : G) (r : K) :
    gradeByDegDecompose (K := K) deg (single g r) = DirectSum.of (fun i ↦ gradeByDeg K deg i)
      (degVal deg g) ⟨single g r, single_mem_gradeByDeg deg g r⟩ := by
  refine (MonoidAlgebra.lift_single _ _ _).trans ((DirectSum.of_smul K _ _ _).symm.trans ?_)
  refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext rfl ?_)
  change r • single g (1 : K) = single g r; rw [smul_single, smul_eq_mul, mul_one]

/-- Internal `GradedAlgebra` instance for `gradeByDeg K deg` indexed over `ℤ`. -/
noncomputable instance instGradedAlgebraGradeByDeg (deg : G →* Multiplicative ℤ) :
    GradedAlgebra (gradeByDeg K deg) :=
  GradedAlgebra.ofAlgHom _ (gradeByDegDecompose deg) (by ext g; simp) fun i ⟨x, hx⟩ ↦ by
    classical
    have hsum : x = ∑ g ∈ x.coeff.support.attach, single g.1 (x.coeff g.1) := by
      rw [Finset.sum_attach (f := fun g ↦ single g (x.coeff g))]
      exact (coeff_injective <| by rw [coeff_sum]; exact Finsupp.sum_single x.coeff).symm
    change gradeByDegDecompose (K := K) deg x = _
    calc gradeByDegDecompose (K := K) deg x
        = ∑ g ∈ x.coeff.support.attach,
            gradeByDegDecompose (K := K) deg (single g.1 (x.coeff g.1)) := by
            conv_lhs => rw [hsum, map_sum]
      _ = ∑ g ∈ x.coeff.support.attach, DirectSum.of (fun j ↦ gradeByDeg K deg j) i
            ⟨single g.1 (x.coeff g.1), single_mem_gradeByDeg_of_eq deg (hx g.1 g.2) _⟩ :=
          Finset.sum_congr rfl fun g _ ↦ (gradeByDegDecompose_single deg g.1 _).trans
            (DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (hx g.1 g.2) rfl))
      _ = DirectSum.of (fun j ↦ gradeByDeg K deg j) i ⟨x, hx⟩ := by
          rw [← map_sum]; congr 1; exact Subtype.ext (by simpa [Submodule.coe_sum] using hsum.symm)

theorem decompose_gradeByDeg_single (deg : G →* Multiplicative ℤ) (g : G) (r : K) :
    DirectSum.decompose (gradeByDeg K deg) (single g r) = DirectSum.of (fun i ↦ gradeByDeg K deg i)
      (degVal deg g) ⟨single g r, single_mem_gradeByDeg deg g r⟩ := gradeByDegDecompose_single _ g r
variable (K) in
/-- `gradeByDeg K deg` defines an internal direct sum decomposition of `MonoidAlgebra K G`. -/
theorem isInternal_gradeByDeg (deg : G →* Multiplicative ℤ) :
    DirectSum.IsInternal (gradeByDeg K deg) := DirectSum.Decomposition.isInternal _
end Grading

/-! ### 2. Signed conjugacy-action groupoid `Γ` -/

/-- Signed group elements `±G = ℤˣ × G`. -/
abbrev SignedGroup (G : Type*) := ℤˣ × G

section SignedGroupBasic
variable {G : Type*}
/-- Positive embedding `g ↦ (+1, g)` into `SignedGroup G`. -/
@[expose] def pos (g : G) : SignedGroup G := (1, g)
/-- Negative embedding `g ↦ (-1, g)` into `SignedGroup G`. -/
@[expose] def neg (g : G) : SignedGroup G := (-1, g)
/-- Sign-flip involution `(ε, g) ↦ (-ε, g)` on `SignedGroup G`. -/
@[expose] def negSign (u : SignedGroup G) : SignedGroup G := (-u.1, u.2)
@[simp, grind =] theorem pos_fst (g : G) : (pos g).1 = 1 := by rfl
@[simp, grind =] theorem pos_snd (g : G) : (pos g).2 = g := by rfl
@[simp, grind =] theorem neg_fst (g : G) : (neg g).1 = -1 := by rfl
@[simp, grind =] theorem neg_snd (g : G) : (neg g).2 = g := by rfl
@[simp, grind =] theorem negSign_fst (u : SignedGroup G) : (negSign u).1 = -u.1 := by rfl
@[simp, grind =] theorem negSign_snd (u : SignedGroup G) : (negSign u).2 = u.2 := by rfl
@[simp, grind =] theorem negSign_pos (g : G) : negSign (pos g) = neg g := by rfl
@[simp, grind =] theorem negSign_neg (g : G) : negSign (neg g) = pos g := Prod.ext (neg_neg 1) rfl
@[simp, grind =] theorem negSign_negSign (u : SignedGroup G) : negSign (negSign u) = u :=
  Prod.ext (neg_neg u.1) rfl
theorem pos_injective : Function.Injective (pos : G → SignedGroup G) :=
  fun _ _ h ↦ congrArg Prod.snd h
/-- Every element of `SignedGroup G` is either `pos u.2` or `neg u.2`. -/
theorem signedGroup_eq_pos_or_neg (u : SignedGroup G) : u = pos u.2 ∨ u = neg u.2 :=
  (Int.units_eq_one_or u.1).imp (fun h ↦ Prod.ext h rfl) (fun h ↦ Prod.ext h rfl)
end SignedGroupBasic

section ConjugacyGroupoid
variable {G : Type*} [Group G]
@[simp, grind =] theorem pos_one : pos (1 : G) = 1 := by rfl
theorem pos_mul (g h : G) : pos (g * h) = pos g * pos h := Prod.ext (one_mul 1).symm rfl
theorem pos_inv (g : G) : pos g⁻¹ = (pos g)⁻¹ := Prod.ext inv_one.symm rfl
theorem negSign_mul_left (u v : SignedGroup G) : negSign u * v = negSign (u * v) :=
  Prod.ext (neg_mul u.1 v.1) rfl
theorem mul_negSign_right (u v : SignedGroup G) : u * negSign v = negSign (u * v) :=
  Prod.ext (mul_neg u.1 v.1) rfl
theorem negSign_inv (u : SignedGroup G) : (negSign u)⁻¹ = negSign u⁻¹ := by
  rcases u with ⟨ε, g⟩; rcases Int.units_eq_one_or ε with rfl | rfl <;> exact Prod.ext rfl rfl

/-- The central sign element `((-1)^{|v|}, 1)` in `SignedGroup G`. -/
@[expose] def signedDegSign (deg : G →* Multiplicative ℤ) (v : SignedGroup G) : SignedGroup G :=
  ((degVal deg v.2).negOnePow, 1)
@[simp, grind =] theorem signedDegSign_fst (deg : G →* Multiplicative ℤ) (v : SignedGroup G) :
    (signedDegSign deg v).1 = (degVal deg v.2).negOnePow := by rfl
@[simp, grind =] theorem signedDegSign_snd (deg : G →* Multiplicative ℤ) (v : SignedGroup G) :
    (signedDegSign deg v).2 = 1 := by rfl
@[simp, grind =] theorem signedDegSign_one (deg : G →* Multiplicative ℤ) :
    signedDegSign deg (1 : SignedGroup G) = 1 := Prod.ext (by simp) rfl
@[simp, grind =] theorem signedDegSign_mul (deg : G →* Multiplicative ℤ) (v₁ v₂ : SignedGroup G) :
    signedDegSign deg (v₁ * v₂) = signedDegSign deg v₁ * signedDegSign deg v₂ :=
  Prod.ext (by simp [Int.negOnePow_add]) (one_mul 1).symm
@[simp, grind =] theorem signedDegSign_inv (deg : G →* Multiplicative ℤ) (v : SignedGroup G) :
    signedDegSign deg v⁻¹ = signedDegSign deg v := Prod.ext (by simp) rfl
@[simp, grind =] theorem signedDegSign_negSign (deg : G →* Multiplicative ℤ) (v : SignedGroup G) :
    signedDegSign deg (negSign v) = signedDegSign deg v := by rfl
theorem signedDegSign_comm (deg : G →* Multiplicative ℤ) (v u : SignedGroup G) :
    signedDegSign deg v * u = u * signedDegSign deg v :=
  Prod.ext (mul_comm _ u.1) (by simp [signedDegSign])
@[simp] theorem signedDegSign_mul_self (deg : G →* Multiplicative ℤ) (v : SignedGroup G) :
    signedDegSign deg v * signedDegSign deg v = 1 := Prod.ext (Int.units_mul_self _) (one_mul 1)
theorem signedDegSign_conj_cancel (deg : G →* Multiplicative ℤ) (v u : SignedGroup G) :
    signedDegSign deg v * v * (signedDegSign deg v * v⁻¹ * u) = u := by
  refine Prod.ext ?_ (by simp [signedDegSign, mul_assoc])
  dsimp only [signedDegSign, Prod.fst_mul, Prod.fst_inv]
  rcases Int.units_eq_one_or (degVal deg v.2).negOnePow with hs | hs <;>
    rcases Int.units_eq_one_or v.1 with hv | hv <;> simp [hs, hv]
@[simp, grind =] theorem signedDegSign_eq_one_iff (deg : G →* Multiplicative ℤ)
    (v : SignedGroup G) : signedDegSign deg v = 1 ↔ Even (degVal deg v.2) := by
  rw [Prod.ext_iff, signedDegSign_fst, signedDegSign_snd]; simp [Int.negOnePow_eq_one_iff]

/-- Source object of a pair `(u, v) ∈ ±G × ±G` in the groupoid `Γ`: `(-1)^{|v|} v⁻¹ u`. -/
@[expose] def signedSource (deg : G →* Multiplicative ℤ) (u v : SignedGroup G) : SignedGroup G :=
  signedDegSign deg v * v⁻¹ * u
/-- Target object of a pair `(u, v) ∈ ±G × ±G` in the groupoid `Γ`: `u v⁻¹`. -/
@[expose] def signedTarget (u v : SignedGroup G) : SignedGroup G := u * v⁻¹
theorem signedSource_def (deg : G →* Multiplicative ℤ) (u v : SignedGroup G) :
    signedSource deg u v = signedDegSign deg v * v⁻¹ * u := by rfl
theorem signedTarget_def (u v : SignedGroup G) : signedTarget u v = u * v⁻¹ := by rfl
@[simp, grind =] theorem signedSource_fst (deg : G →* Multiplicative ℤ) (u v : SignedGroup G) :
    (signedSource deg u v).1 = (degVal deg v.2).negOnePow * v.1⁻¹ * u.1 := by rfl
@[simp, grind =] theorem signedSource_snd (deg : G →* Multiplicative ℤ) (u v : SignedGroup G) :
    (signedSource deg u v).2 = 1 * v.2⁻¹ * u.2 := by rfl
@[simp, grind =] theorem signedTarget_fst (u v : SignedGroup G) :
    (signedTarget u v).1 = u.1 * v.1⁻¹ := by rfl
@[simp, grind =] theorem signedTarget_snd (u v : SignedGroup G) :
    (signedTarget u v).2 = u.2 * v.2⁻¹ := by rfl
@[simp, grind =] theorem signedSource_negSign_fst (deg : G →* Multiplicative ℤ)
    (u v : SignedGroup G) : signedSource deg (negSign u) v = negSign (signedSource deg u v) := by
  simp [signedSource, mul_negSign_right]
@[simp, grind =] theorem signedTarget_negSign_fst (u v : SignedGroup G) :
    signedTarget (negSign u) v = negSign (signedTarget u v) := negSign_mul_left u v⁻¹
@[simp, grind =] theorem signedSource_negSign_snd (deg : G →* Multiplicative ℤ)
    (u v : SignedGroup G) : signedSource deg u (negSign v) = negSign (signedSource deg u v) := by
  simp [signedSource, negSign_inv, negSign_mul_left, mul_negSign_right]
@[simp, grind =] theorem signedTarget_negSign_snd (u v : SignedGroup G) :
    signedTarget u (negSign v) = negSign (signedTarget u v) := by
  simp [signedTarget, negSign_inv, mul_negSign_right]

theorem signedSource_comp_pair (deg : G →* Multiplicative ℤ) (u₁ v₁ v₂ : SignedGroup G) :
    signedSource deg (signedDegSign deg v₂ * v₂ * u₁) (v₂ * v₁) = signedSource deg u₁ v₁ := by
  refine Prod.ext ?_ (by simp [signedSource, mul_assoc])
  dsimp only [signedSource, signedDegSign, Prod.fst_mul, Prod.fst_inv, Prod.snd_mul]
  rw [degVal_mul, Int.negOnePow_add, mul_inv_rev]
  rcases Int.units_eq_one_or (degVal deg v₂.2).negOnePow with hs | hs <;>
    rcases Int.units_eq_one_or v₂.1 with hv | hv <;> simp [hs, hv, mul_assoc, mul_left_comm]

theorem signedTarget_comp_pair (deg : G →* Multiplicative ℤ)
    {u₁ v₁ u₂ v₂ : SignedGroup G} (h : signedTarget u₁ v₁ = signedSource deg u₂ v₂) :
    signedTarget (signedDegSign deg v₂ * v₂ * u₁) (v₂ * v₁) = signedTarget u₂ v₂ := by
  have h' : u₁ * v₁⁻¹ = signedDegSign deg v₂ * v₂⁻¹ * u₂ := h
  rw [signedTarget_def, mul_inv_rev, ← mul_assoc _ v₁⁻¹, mul_assoc _ u₁ v₁⁻¹, h',
    signedDegSign_conj_cancel, ← signedTarget_def]

/-- Object type of the signed conjugacy-action groupoid `Γ` associated to `(G, deg)`. -/
@[ext] structure GammaObj (deg : G →* Multiplicative ℤ) where
  /-- Underlying signed group element in `±G`. -/
  toSigned : SignedGroup G

/-- Morphisms in `Γ` from `a` to `b`: pairs `(u, v) ∈ ±G × ±G` with `s(u, v) = a`, `t(u, v) = b`. -/
@[ext] structure GammaHom {deg : G →* Multiplicative ℤ} (a b : GammaObj deg) where
  /-- Underlying pair `(u, v) ∈ ±G × ±G`. -/
  val : SignedGroup G × SignedGroup G
  /-- Source condition `(-1)^{|v|} v⁻¹ u = a`. -/
  source_eq : signedSource deg val.1 val.2 = a.toSigned
  /-- Target condition `u v⁻¹ = b`. -/
  target_eq : signedTarget val.1 val.2 = b.toSigned

/-- Groupoid structure on `GammaObj deg` with `(u₂, v₂) ∘ (u₁, v₁) = ((-1)^{|v₂|} v₂ u₁, v₂ v₁)`. -/
instance instGroupoidGammaObj (deg : G →* Multiplicative ℤ) : Groupoid (GammaObj deg) where
  Hom a b := GammaHom a b
  id a := ⟨(a.toSigned, 1), by simp [signedSource], by simp [signedTarget]⟩
  comp f g := ⟨(signedDegSign deg g.val.2 * g.val.2 * f.val.1, g.val.2 * f.val.2),
    (signedSource_comp_pair deg f.val.1 f.val.2 g.val.2).trans f.source_eq,
    (signedTarget_comp_pair deg (f.target_eq.trans g.source_eq.symm)).trans g.target_eq⟩
  id_comp f := GammaHom.ext <| Prod.ext
    (by dsimp only; rw [← f.source_eq, signedSource_def, signedDegSign_conj_cancel])
    (mul_one f.val.2)
  comp_id f := GammaHom.ext (by simp)
  assoc f g h := GammaHom.ext <| Prod.ext
    (Prod.ext (by dsimp only [signedDegSign, Prod.fst_mul, Prod.snd_mul]; rw [degVal_mul,
        Int.negOnePow_add]; simp [mul_assoc, mul_left_comm, mul_comm])
      (by simp [signedDegSign, mul_assoc]))
    (mul_assoc h.val.2 g.val.2 f.val.2).symm
  inv f := ⟨(signedDegSign deg f.val.2 * f.val.2⁻¹ * f.val.1 * f.val.2⁻¹, f.val.2⁻¹),
    by dsimp only; rw [← f.target_eq, signedSource_def, signedTarget_def, signedDegSign_inv,
      inv_inv, ← mul_assoc (signedDegSign deg f.val.2 * f.val.2), signedDegSign_conj_cancel],
    by dsimp only; rw [← f.source_eq, signedTarget_def, signedSource_def, inv_inv,
      inv_mul_cancel_right]⟩
  inv_comp f := GammaHom.ext <| Prod.ext
    (by dsimp only; rw [← f.target_eq, signedTarget_def,
      ← mul_assoc (signedDegSign deg f.val.2 * f.val.2), signedDegSign_conj_cancel])
    (mul_inv_cancel f.val.2)
  comp_inv f := GammaHom.ext <| Prod.ext
    (by dsimp only; rw [← f.source_eq, signedSource_def, signedDegSign_inv])
    (inv_mul_cancel f.val.2)

@[ext] theorem hom_ext {deg : G →* Multiplicative ℤ} {a b : GammaObj deg} {f g : a ⟶ b}
    (h : GammaHom.val f = GammaHom.val g) : f = g := GammaHom.ext h
@[simp, grind =] theorem id_val {deg : G →* Multiplicative ℤ} (a : GammaObj deg) :
    GammaHom.val (𝟙 a) = (a.toSigned, 1) := by rfl
@[simp, grind =] theorem comp_val {deg : G →* Multiplicative ℤ} {a b c : GammaObj deg}
    (f : a ⟶ b) (g : b ⟶ c) : GammaHom.val (f ≫ g) =
      (signedDegSign deg (GammaHom.val g).2 * (GammaHom.val g).2 * (GammaHom.val f).1,
        (GammaHom.val g).2 * (GammaHom.val f).2) := by rfl
@[grind =] theorem groupoidInv_val {deg : G →* Multiplicative ℤ} {a b : GammaObj deg}
    (f : a ⟶ b) : GammaHom.val (Groupoid.inv f) = (signedDegSign deg (GammaHom.val f).2 *
      (GammaHom.val f).2⁻¹ * (GammaHom.val f).1 * (GammaHom.val f).2⁻¹,
      (GammaHom.val f).2⁻¹) := by rfl
@[simp, grind =] theorem inv_val {deg : G →* Multiplicative ℤ} {a b : GammaObj deg} (f : a ⟶ b) :
    GammaHom.val (CategoryTheory.inv f) = (signedDegSign deg (GammaHom.val f).2 *
      (GammaHom.val f).2⁻¹ * (GammaHom.val f).1 * (GammaHom.val f).2⁻¹, (GammaHom.val f).2⁻¹) := by
  rw [← Groupoid.inv_eq_inv]; rfl

/-- Canonical morphism `⟨s(u, v)⟩ ⟶ ⟨t(u, v)⟩` in `Γ` attached to `(u, v) ∈ ±G × ±G`. -/
@[expose] def gammaHomOfPair (deg : G →* Multiplicative ℤ) (u v : SignedGroup G) :
    (⟨signedSource deg u v⟩ : GammaObj deg) ⟶ ⟨signedTarget u v⟩ := GammaHom.mk (u, v) rfl rfl
@[simp, grind =] theorem gammaHomOfPair_val (deg : G →* Multiplicative ℤ) (u v : SignedGroup G) :
    GammaHom.val (gammaHomOfPair deg u v) = (u, v) := by rfl
theorem hom_fst_eq_source {deg : G →* Multiplicative ℤ} {a b : GammaObj deg} (f : a ⟶ b) :
    (GammaHom.val f).1 = signedDegSign deg (GammaHom.val f).2 * (GammaHom.val f).2 * a.toSigned :=
  by rw [← GammaHom.source_eq f, signedSource_def, signedDegSign_conj_cancel]
theorem hom_fst_eq_target {deg : G →* Multiplicative ℤ} {a b : GammaObj deg} (f : a ⟶ b) :
    (GammaHom.val f).1 = b.toSigned * (GammaHom.val f).2 := by
  rw [← GammaHom.target_eq f, signedTarget_def, inv_mul_cancel_right]
theorem target_eq_signed_conj_source {deg : G →* Multiplicative ℤ} {a b : GammaObj deg}
    (f : a ⟶ b) : b.toSigned = signedDegSign deg (GammaHom.val f).2 * (GammaHom.val f).2 *
      a.toSigned * (GammaHom.val f).2⁻¹ := by
  rw [← GammaHom.target_eq f, signedTarget_def, hom_fst_eq_source f]

/-- Construct a morphism `a ⟶ b` in `Γ` from `v ∈ ±G` satisfying `b = (-1)^{|v|} v a v⁻¹`. -/
def gammaHomOfConj {deg : G →* Multiplicative ℤ} {a b : GammaObj deg} (v : SignedGroup G)
    (hv : b.toSigned = signedDegSign deg v * v * a.toSigned * v⁻¹) : a ⟶ b :=
  GammaHom.mk (signedDegSign deg v * v * a.toSigned, v)
    (by simpa [signedSource_def] using signedDegSign_conj_cancel deg v⁻¹ a.toSigned) hv.symm
@[simp, grind =] theorem gammaHomOfConj_val {deg : G →* Multiplicative ℤ} {a b : GammaObj deg}
    (v : SignedGroup G) (hv : b.toSigned = signedDegSign deg v * v * a.toSigned * v⁻¹) :
    GammaHom.val (gammaHomOfConj v hv) = (signedDegSign deg v * v * a.toSigned, v) := by rfl

/-- A morphism `a ⟶ b` in `Γ` exists if and only if `b = (-1)^{|v|} v a v⁻¹` for some `v ∈ ±G`. -/
theorem nonempty_gammaHom_iff {deg : G →* Multiplicative ℤ} (a b : GammaObj deg) :
    Nonempty (a ⟶ b) ↔
      ∃ v : SignedGroup G, b.toSigned = signedDegSign deg v * v * a.toSigned * v⁻¹ :=
  ⟨fun ⟨f⟩ ↦ ⟨(GammaHom.val f).2, target_eq_signed_conj_source f⟩,
    fun ⟨v, hv⟩ ↦ ⟨gammaHomOfConj v hv⟩⟩

/-! ### 3. Signed conjugation action and `ActionCategory` equivalence -/

/-- Signed conjugation action of `SignedGroup G` on `GammaObj deg`: `v • a = (-1)^{|v|} v a v⁻¹`. -/
instance instMulActionSignedGroupGammaObj (deg : G →* Multiplicative ℤ) :
    MulAction (SignedGroup G) (GammaObj deg) where
  smul v a := ⟨signedDegSign deg v * v * a.toSigned * v⁻¹⟩
  one_smul a := GammaObj.ext (by change signedDegSign deg 1 * 1 * a.toSigned * 1⁻¹ = _; simp)
  mul_smul v₁ v₂ a := GammaObj.ext <| Prod.ext
    (by change (signedDegSign deg (v₁ * v₂) * (v₁ * v₂) * a.toSigned * (v₁ * v₂)⁻¹).1 =
        (signedDegSign deg v₁ * v₁ * (signedDegSign deg v₂ * v₂ * a.toSigned * v₂⁻¹) * v₁⁻¹).1
        simp [mul_assoc, mul_comm])
    (by change (signedDegSign deg (v₁ * v₂) * (v₁ * v₂) * a.toSigned * (v₁ * v₂)⁻¹).2 =
        (signedDegSign deg v₁ * v₁ * (signedDegSign deg v₂ * v₂ * a.toSigned * v₂⁻¹) * v₁⁻¹).2
        simp [mul_assoc])
@[simp, grind =] theorem smul_toSigned {deg : G →* Multiplicative ℤ} (v : SignedGroup G)
    (a : GammaObj deg) : (v • a).toSigned = signedDegSign deg v * v * a.toSigned * v⁻¹ := by rfl

/-- Functor from `Γ` to `ActionCategory (SignedGroup G) (GammaObj deg)` sending `(u, v)` to `v`. -/
def gammaToActionCategory (deg : G →* Multiplicative ℤ) :
    GammaObj deg ⥤ ActionCategory (SignedGroup G) (GammaObj deg) where
  obj a := ActionCategory.objEquiv (SignedGroup G) (GammaObj deg) a
  map f := Functor.Elements.homMk (GammaHom.val f).2
    (GammaObj.ext (target_eq_signed_conj_source f).symm)
  map_id _ := Functor.Elements.hom_ext rfl; map_comp _ _ := Functor.Elements.hom_ext rfl

/-- Inverse functor from `ActionCategory (SignedGroup G) (GammaObj deg)` to `Γ`. -/
def actionCategoryToGamma (deg : G →* Multiplicative ℤ) :
    ActionCategory (SignedGroup G) (GammaObj deg) ⥤ GammaObj deg where
  obj x := x.back; map f := gammaHomOfConj f.hom (congrArg GammaObj.toSigned f.map_val.symm)
  map_id x := hom_ext <| Prod.ext
    (by change signedDegSign deg 1 * 1 * x.back.toSigned = x.back.toSigned; simp) rfl
  map_comp {x _ _} f g := hom_ext <| Prod.ext (Prod.ext
    (by change (degVal deg (g.hom.2 * f.hom.2)).negOnePow * (g.hom.1 * f.hom.1) *
          x.back.toSigned.1 = (degVal deg g.hom.2).negOnePow * g.hom.1 *
            ((degVal deg f.hom.2).negOnePow * f.hom.1 * x.back.toSigned.1)
        rw [degVal_mul, Int.negOnePow_add]; simp [mul_assoc, mul_left_comm, mul_comm])
    (by change 1 * (g.hom.2 * f.hom.2) * x.back.toSigned.2 =
          1 * g.hom.2 * (1 * f.hom.2 * x.back.toSigned.2); simp [mul_assoc])) rfl

/-- Categorical equivalence between `Γ` and the action groupoid of signed conjugation on `±G`. -/
def gammaEquivActionCategory (deg : G →* Multiplicative ℤ) :
    GammaObj deg ≌ ActionCategory (SignedGroup G) (GammaObj deg) :=
  CategoryTheory.Equivalence.mk (gammaToActionCategory deg) (actionCategoryToGamma deg)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {a _} f ↦ hom_ext <| Prod.ext
      (by change signedDegSign deg 1 * 1 * (GammaHom.val f).1 =
            signedDegSign deg (GammaHom.val f).2 * (GammaHom.val f).2 * a.toSigned
          simp [hom_fst_eq_source f])
      (by change (1 : SignedGroup G) * (GammaHom.val f).2 = (GammaHom.val f).2 * 1; simp))
    (NatIso.ofComponents
      (fun x ↦ eqToIso (show (actionCategoryToGamma deg ⋙ gammaToActionCategory deg).obj x =
        (𝟭 _).obj x from ActionCategory.back_coe x))
      fun f ↦ Functor.Elements.hom_ext <| by
        rw [ActionCategory.comp_hom, ActionCategory.comp_hom, eqToIso.hom, eqToIso.hom,
          ActionCategory.eqToHom_hom, ActionCategory.eqToHom_hom]
        let m : SignedGroup G := f.hom; change (1 : SignedGroup G) * m = m * 1; simp)

/-! ### 4. Loops, connected components, and free-transitive vertex-group actions -/

/-- An element `v ∈ ±G` stabilizes `a : GammaObj deg` under signed conjugation if and only if
`v.2` has even degree and commutes with `a.toSigned.2`. -/
theorem mem_stabilizer_gammaObj_iff {deg : G →* Multiplicative ℤ} (a : GammaObj deg)
    (v : SignedGroup G) : v ∈ MulAction.stabilizer (SignedGroup G) a ↔
      Even (degVal deg v.2) ∧ v.2 ∈ Subgroup.centralizer {a.toSigned.2} := by
  rw [MulAction.mem_stabilizer_iff, GammaObj.ext_iff, smul_toSigned, Prod.ext_iff,
    Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
  simp only [signedDegSign_fst, signedDegSign_snd, Prod.fst_mul, Prod.fst_inv,
    Prod.snd_mul, Prod.snd_inv, one_mul]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨heven, hcent⟩ ↦ ⟨?_, by rw [hcent, mul_assoc, mul_inv_cancel,
    mul_one]⟩⟩
  · have hcomm : (degVal deg v.2).negOnePow * v.1 * a.toSigned.1 * v.1⁻¹ =
        (degVal deg v.2).negOnePow * a.toSigned.1 := by
      rcases Int.units_eq_one_or v.1 with hv | hv <;> simp [hv]
    exact ⟨(Int.negOnePow_eq_one_iff _).mp (mul_eq_right.mp (hcomm ▸ h1)),
      by simpa [mul_assoc] using congrArg (· * v.2) h2⟩
  · rw [(Int.negOnePow_eq_one_iff _).mpr heven, one_mul]
    rcases Int.units_eq_one_or v.1 with hv | hv <;> simp [hv]

/-- A pair `(u, v) ∈ ±G × ±G` defines a loop `a ⟶ a` in `Γ` if and only if `u = a v`,
`degVal deg v.2` is even, and `v.2` centralizes `a.toSigned.2`. -/
theorem gammaHom_loop_iff {deg : G →* Multiplicative ℤ} (a : GammaObj deg)
    (u v : SignedGroup G) : (signedSource deg u v = a.toSigned ∧ signedTarget u v = a.toSigned) ↔
      u = a.toSigned * v ∧ Even (degVal deg v.2) ∧ v.2 ∈ Subgroup.centralizer {a.toSigned.2} := by
  rw [← mem_stabilizer_gammaObj_iff a v, MulAction.mem_stabilizer_iff, GammaObj.ext_iff,
    smul_toSigned]
  refine ⟨fun ⟨hs, ht⟩ ↦ ⟨by simpa [signedTarget_def, mul_assoc] using congrArg (· * v) ht,
    by simpa [hs, ht] using (target_eq_signed_conj_source (gammaHomOfPair deg u v)).symm⟩, ?_⟩
  rintro ⟨rfl, hv⟩; refine ⟨?_, by simp [signedTarget_def]⟩
  rw [signedSource_def]; conv_lhs => rw [← hv]
  rw [inv_mul_cancel_right]; simpa using signedDegSign_conj_cancel deg v⁻¹ a.toSigned

/-- Every endomorphism loop `f : a ⟶ a` in `Γ` satisfies `f.val.1 = a.toSigned * f.val.2`,
`Even (degVal deg f.val.2.2)`, and `f.val.2.2 ∈ Subgroup.centralizer {a.toSigned.2}`. -/
theorem loop_characterization {deg : G →* Multiplicative ℤ} {a : GammaObj deg} (f : a ⟶ a) :
    (GammaHom.val f).1 = a.toSigned * (GammaHom.val f).2 ∧
      Even (degVal deg (GammaHom.val f).2.2) ∧
      (GammaHom.val f).2.2 ∈ Subgroup.centralizer {a.toSigned.2} :=
  (gammaHom_loop_iff a (GammaHom.val f).1 (GammaHom.val f).2).mp
    ⟨GammaHom.source_eq f, GammaHom.target_eq f⟩

/-- Construct a loop `a ⟶ a` in `Γ` from `v ∈ ±G` of even degree centralizing `a.toSigned.2`. -/
def mkLoop {deg : G →* Multiplicative ℤ} (a : GammaObj deg) (v : SignedGroup G)
    (heven : Even (degVal deg v.2)) (hcent : v.2 ∈ Subgroup.centralizer {a.toSigned.2}) : a ⟶ a :=
  GammaHom.mk (a.toSigned * v, v)
    (((gammaHom_loop_iff a (a.toSigned * v) v).mpr ⟨rfl, heven, hcent⟩).1)
    (((gammaHom_loop_iff a (a.toSigned * v) v).mpr ⟨rfl, heven, hcent⟩).2)
@[simp, grind =] theorem mkLoop_val {deg : G →* Multiplicative ℤ} (a : GammaObj deg)
    (v : SignedGroup G) (heven : Even (degVal deg v.2))
    (hcent : v.2 ∈ Subgroup.centralizer {a.toSigned.2}) :
    GammaHom.val (mkLoop a v heven hcent) = (a.toSigned * v, v) := by rfl

/-- Two objects `a, b` lie in the same signed-conjugation orbit if and only if
`b = (-1)^{|t|} t⁻¹ a t` for some `t ∈ ±G`. -/
theorem mem_orbit_gammaObj_iff {deg : G →* Multiplicative ℤ} (a b : GammaObj deg) :
    b ∈ MulAction.orbit (SignedGroup G) a ↔
      ∃ t : SignedGroup G, b.toSigned = signedDegSign deg t * t⁻¹ * a.toSigned * t :=
  MulAction.mem_orbit_iff.trans ⟨fun ⟨v, hv⟩ ↦ ⟨v⁻¹, by subst hv; simp⟩,
    fun ⟨t, ht⟩ ↦ ⟨t⁻¹, GammaObj.ext (by simpa using ht.symm)⟩⟩

/-- Orbit quotient indexing the connected components `[a]` of `Γ`. -/
abbrev GammaOrbitQuot (deg : G →* Multiplicative ℤ) :=
  MulAction.orbitRel.Quotient (SignedGroup G) (GammaObj deg)
/-- Quotient projection sending an object `a` of `Γ` to its signed-conjugacy orbit `[a]`. -/
def gammaOrbitMk {deg : G →* Multiplicative ℤ} (a : GammaObj deg) : GammaOrbitQuot deg :=
  Quotient.mk (MulAction.orbitRel (SignedGroup G) (GammaObj deg)) a

/-- Connected-component full subgroupoid `Γ_{[a]}` on the signed-conjugacy orbit `o` in `Γ`. -/
@[ext] structure GammaComponent (deg : G →* Multiplicative ℤ) (o : GammaOrbitQuot deg) where
  /-- Underlying object in `Γ`. -/
  obj : GammaObj deg
  /-- Proof that `obj` lies in the orbit `o`. -/
  mem_orbit : gammaOrbitMk obj = o

/-- Groupoid structure on `GammaComponent deg o` inherited as a full subgroupoid of `Γ`. -/
instance instGroupoidGammaComponent (deg : G →* Multiplicative ℤ) (o : GammaOrbitQuot deg) :
    Groupoid (GammaComponent deg o) where
  Hom x y := x.obj ⟶ y.obj; id x := 𝟙 x.obj; comp f g := f ≫ g
  id_comp := Category.id_comp; comp_id := Category.comp_id; assoc := Category.assoc
  inv f := Groupoid.inv f; inv_comp := Groupoid.inv_comp; comp_inv := Groupoid.comp_inv

/-- Full and faithful inclusion functor of the connected component `Γ_o` into `Γ`. -/
def gammaComponentIncl (deg : G →* Multiplicative ℤ) (o : GammaOrbitQuot deg) :
    GammaComponent deg o ⥤ GammaObj deg where obj x := x.obj; map f := f
theorem gammaOrbitMk_eq_of_hom {deg : G →* Multiplicative ℤ} {a b : GammaObj deg}
    (f : a ⟶ b) : gammaOrbitMk a = gammaOrbitMk b := by
  unfold gammaOrbitMk; apply Quotient.sound
  change MulAction.orbitRel (SignedGroup G) (GammaObj deg) a b
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨(GammaHom.val f).2⁻¹, GammaObj.ext ?_⟩
  rw [smul_toSigned, signedDegSign_inv, inv_inv, target_eq_signed_conj_source f,
    mul_assoc (signedDegSign deg (GammaHom.val f).2 * (GammaHom.val f).2⁻¹), inv_mul_cancel_right]
  simpa using signedDegSign_conj_cancel deg (GammaHom.val f).2⁻¹ a.toSigned

/-- Canonical functor assembling the orbit subgroupoids `Γ_o` into `Γ`. -/
def sigmaComponentsToGamma (deg : G →* Multiplicative ℤ) :
    (Σ o : GammaOrbitQuot deg, GammaComponent deg o) ⥤ GammaObj deg :=
  Sigma.desc (gammaComponentIncl deg)
/-- `sigmaComponentsToGamma deg` is faithful. -/
instance instFaithfulSigmaComponentsToGamma (deg : G →* Multiplicative ℤ) :
    (sigmaComponentsToGamma deg).Faithful where
  map_injective {X Y f₁ f₂} h := by
    rcases f₁ with ⟨g₁⟩; rcases f₂ with ⟨g₂⟩; exact congrArg Sigma.SigmaHom.mk h
/-- `sigmaComponentsToGamma deg` is full. -/
instance instFullSigmaComponentsToGamma (deg : G →* Multiplicative ℤ) :
    (sigmaComponentsToGamma deg).Full where
  map_surjective {X Y} f := by
    rcases X with ⟨o₁, x⟩; rcases Y with ⟨o₂, y⟩
    obtain rfl : o₁ = o₂ := x.mem_orbit.symm.trans ((gammaOrbitMk_eq_of_hom f).trans y.mem_orbit)
    exact ⟨Sigma.SigmaHom.mk f, rfl⟩
/-- `sigmaComponentsToGamma deg` is essentially surjective. -/
instance instEssSurjSigmaComponentsToGamma (deg : G →* Multiplicative ℤ) :
    (sigmaComponentsToGamma deg).EssSurj where
  mem_essImage a := ⟨⟨gammaOrbitMk a, ⟨a, rfl⟩⟩, ⟨Iso.refl a⟩⟩
/-- `sigmaComponentsToGamma deg` is an equivalence of categories. -/
instance instIsEquivalenceSigmaComponentsToGamma (deg : G →* Multiplicative ℤ) :
    (sigmaComponentsToGamma deg).IsEquivalence where
/-- Coproduct decomposition `Γ ≌ ∐_o Γ_o` of `Γ` into its connected-component subgroupoids. -/
noncomputable def gammaEquivSigmaComponents (deg : G →* Multiplicative ℤ) :
    GammaObj deg ≌ Σ o : GammaOrbitQuot deg, GammaComponent deg o :=
  (sigmaComponentsToGamma deg).asEquivalence.symm

/-- Precomposition by loops `a ⟶ a` acts freely and transitively on `a ⟶ b`. -/
theorem existsUnique_left_loop_comp {deg : G →* Multiplicative ℤ} {a b : GammaObj deg}
    (f₁ f₂ : a ⟶ b) : ∃! φ : a ⟶ a, φ ≫ f₁ = f₂ :=
  ⟨f₂ ≫ inv f₁, by simp, fun _ hφ ↦ by simp [← hφ]⟩
/-- Postcomposition by loops `b ⟶ b` acts freely and transitively on `a ⟶ b`. -/
theorem existsUnique_right_loop_comp {deg : G →* Multiplicative ℤ} {a b : GammaObj deg}
    (f₁ f₂ : a ⟶ b) : ∃! φ : b ⟶ b, f₁ ≫ φ = f₂ :=
  ⟨inv f₁ ≫ f₂, by simp, fun _ hφ ↦ by simp [← hφ]⟩
/-- Wrapper on `a ⟶ b` carrying the left precomposition `Torsor` instance for `a ⟶ a`. -/
@[ext] structure GammaLeftHom {deg : G →* Multiplicative ℤ} (a b : GammaObj deg) where
  /-- Underlying morphism `a ⟶ b` in `Γ`. -/
  hom : a ⟶ b
/-- Left precomposition action `(φ, ψ) ↦ φ ≫ ψ` of `a ⟶ a` on `GammaLeftHom a b`. -/
instance instMulActionGammaLeftHom {deg : G →* Multiplicative ℤ} (a b : GammaObj deg) :
    MulAction (a ⟶ a) (GammaLeftHom a b) where
  smul φ ψ := ⟨φ ≫ ψ.hom⟩; one_smul ψ := GammaLeftHom.ext (Category.id_comp ψ.hom)
  mul_smul φ₁ φ₂ ψ := GammaLeftHom.ext (Category.assoc φ₁ φ₂ ψ.hom)
@[simp, grind =] theorem gammaLeftHom_smul_hom {deg : G →* Multiplicative ℤ} {a b : GammaObj deg}
    (φ : a ⟶ a) (ψ : GammaLeftHom a b) : (φ • ψ).hom = φ ≫ ψ.hom := by rfl
/-- Torsor division `(ψ₁, ψ₂) ↦ ψ₁ ≫ ψ₂⁻¹` for the left action on `GammaLeftHom a b`. -/
instance instSDivGammaLeftHom {deg : G →* Multiplicative ℤ} (a b : GammaObj deg) :
    SDiv (a ⟶ a) (GammaLeftHom a b) where sdiv ψ₁ ψ₂ := ψ₁.hom ≫ Groupoid.inv ψ₂.hom
@[simp, grind =] theorem gammaLeftHom_sdiv {deg : G →* Multiplicative ℤ} {a b : GammaObj deg}
    (ψ₁ ψ₂ : GammaLeftHom a b) : ψ₁ /ₛ ψ₂ = ψ₁.hom ≫ Groupoid.inv ψ₂.hom := by rfl
/-- When `a ⟶ b` is nonempty, `a ⟶ a` acts freely and transitively on `GammaLeftHom a b`. -/
instance instTorsorGammaLeftHom {deg : G →* Multiplicative ℤ} (a b : GammaObj deg)
    [Nonempty (a ⟶ b)] : Torsor (a ⟶ a) (GammaLeftHom a b) where
  nonempty := Nonempty.map GammaLeftHom.mk inferInstance
  sdiv_smul' ψ₁ ψ₂ := GammaLeftHom.ext <| by
    change (ψ₁.hom ≫ Groupoid.inv ψ₂.hom) ≫ ψ₂.hom = ψ₁.hom; simp
  smul_sdiv' φ ψ := by change (φ ≫ ψ.hom) ≫ Groupoid.inv ψ.hom = φ; simp
/-- Torsor structure on `a ⟶ b` for the right postcomposition action of `End b`. -/
@[instance_reducible] def gammaHomTorsorRight {deg : G →* Multiplicative ℤ} (a b : GammaObj deg)
    [Nonempty (a ⟶ b)] : Torsor (End b) (a ⟶ b) := inferInstance
end ConjugacyGroupoid
end Papers.arxiv_2503_21784
