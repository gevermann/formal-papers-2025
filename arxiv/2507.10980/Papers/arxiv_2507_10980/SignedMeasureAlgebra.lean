module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawn Ong, Dexter Kozen, "A Decision
   Procedure for Probabilistic Kleene Algebra with Angelic Nondeterminism", arXiv:2507.10980,
   https://arxiv.org/abs/2507.10980. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import Mathlib.MeasureTheory.VectorMeasure.Prod
public import Papers.arxiv_2507_10980.FiniteTrees

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Signed Measures on Multisets as ℝ-Algebras (`lem:RAlgSigma` and `lem:RAlgS`)

This module formalizes Lemmas `lem:RAlgSigma` (`main.tex:201-204`) and `lem:RAlgS`
(`main.tex:210-213`) of Ong and Kozen, *A Decision Procedure for Probabilistic Kleene Algebra
with Angelic Nondeterminism* (`arXiv:2507.10980`):

* `SignedMultisetMeasure Γ` (`𝒮(ℕ^(Σ*))`) with convolution `&` and unit `δ_{∅}` is a commutative
  unital associative `ℝ`-algebra, with the cylinder convolution identity (`eq:blah1`).
* `ProbMultisetMeasure Γ` (`𝒟(ℕ^(Σ*))`) embeds injectively into `SignedMultisetMeasure Γ` and is
  closed under Dirac masses, convolution `&`, and finite convex combinations.
* For finite `S`, `FiniteSupportSignedMeasure S` (`𝒮(ℕ^S)`) is a commutative unital associative
  `ℝ`-algebra naturally isomorphic to `MvPolynomial S ℝ` (`ℝ[S]`) via `phiEquiv S`.
-/

public section

namespace Papers.arxiv_2507_10980

open MeasureTheory

/-! ## Shared Signed-Measure Product and Convolution Infrastructure -/

private lemma signedMeasure_isFiniteVariation {X : Type*} [MeasurableSpace X]
    (μ : SignedMeasure X) : IsFiniteMeasure μ.variation := by
  rw [← μ.totalVariation_eq_variation]
  unfold SignedMeasure.totalVariation
  infer_instance

private lemma signedMeasure_hasProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : SignedMeasure X) (ν : SignedMeasure Y) :
    VectorMeasure.HasProd μ ν (ContinuousLinearMap.mul ℝ ℝ) := by
  have : IsFiniteMeasure μ.variation := signedMeasure_isFiniteVariation μ
  infer_instance

private noncomputable def smProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : SignedMeasure X) (ν : SignedMeasure Y) : SignedMeasure (X × Y) :=
  μ.prod ν (ContinuousLinearMap.mul ℝ ℝ)

private lemma smProd_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : SignedMeasure X) (ν : SignedMeasure Y) {s : Set X} {t : Set Y} :
    smProd μ ν (s ×ˢ t) = μ s * ν t := by
  have : VectorMeasure.HasProd μ ν (ContinuousLinearMap.mul ℝ ℝ) := signedMeasure_hasProd μ ν
  simp [smProd]

private lemma smProd_eq_of_forall {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : SignedMeasure X) (ν : SignedMeasure Y) {ρ : SignedMeasure (X × Y)}
    (hρ : ∀ (s : Set X) (t : Set Y), MeasurableSet s → MeasurableSet t →
      ρ (s ×ˢ t) = μ s * ν t) : smProd μ ν = ρ :=
  VectorMeasure.prod_eq_of_forall_apply_prod hρ

private lemma smProd_add_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ μ₂ : SignedMeasure X) (ν : SignedMeasure Y) :
    smProd (μ₁ + μ₂) ν = smProd μ₁ ν + smProd μ₂ ν := by
  apply smProd_eq_of_forall
  intro s t _ _
  simp [smProd_apply, add_mul]

private lemma smProd_add_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : SignedMeasure X) (ν₁ ν₂ : SignedMeasure Y) :
    smProd μ (ν₁ + ν₂) = smProd μ ν₁ + smProd μ ν₂ := by
  apply smProd_eq_of_forall
  intro s t _ _
  simp [smProd_apply, mul_add]

private lemma smProd_zero_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : SignedMeasure Y) : smProd (0 : SignedMeasure X) ν = 0 := by
  apply smProd_eq_of_forall
  intro s t _ _
  simp

private lemma smProd_zero_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : SignedMeasure X) : smProd μ (0 : SignedMeasure Y) = 0 := by
  apply smProd_eq_of_forall
  intro s t _ _
  simp

private lemma smProd_smul_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (r : ℝ) (μ : SignedMeasure X) (ν : SignedMeasure Y) :
    smProd (r • μ) ν = r • smProd μ ν := by
  apply smProd_eq_of_forall
  intro s t _ _
  simp [smProd_apply, mul_assoc]

private lemma smProd_smul_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (r : ℝ) (μ : SignedMeasure X) (ν : SignedMeasure Y) :
    smProd μ (r • ν) = r • smProd μ ν := by
  apply smProd_eq_of_forall
  intro s t _ _
  simp [smProd_apply, mul_left_comm]

private lemma smProd_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : SignedMeasure X) (ν : SignedMeasure Y) :
    (smProd μ ν).map Prod.swap = smProd ν μ := by
  have hflip : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ :=
    ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ mul_comm y x
  simp [smProd, hflip]

private lemma smProd_dirac_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (x : X) (ν : SignedMeasure Y) :
    smProd (VectorMeasure.dirac x (1 : ℝ)) ν = ν.map (Prod.mk x) := by
  apply smProd_eq_of_forall
  intro s t hs ht
  rw [VectorMeasure.map_apply _ measurable_prodMk_left (hs.prod ht)]
  by_cases hx : x ∈ s
  · have hpre : Prod.mk x ⁻¹' (s ×ˢ t) = t := by ext y; simp [hx]
    rw [hpre, VectorMeasure.dirac_apply_of_mem hs hx, one_mul]
  · have hpre : Prod.mk x ⁻¹' (s ×ˢ t) = ∅ := by ext y; simp [hx]
    rw [hpre, VectorMeasure.dirac_apply_of_notMem hx, zero_mul, VectorMeasure.empty]

private lemma smProd_assoc {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : SignedMeasure X) (ν : SignedMeasure Y) (ρ : SignedMeasure Z) :
    (smProd (smProd μ ν) ρ).map MeasurableEquiv.prodAssoc = smProd μ (smProd ν ρ) := by
  classical
  have heq : smProd μ (smProd ν ρ) = (smProd (smProd μ ν) ρ).map MeasurableEquiv.prodAssoc := by
    apply smProd_eq_of_forall
    intro s u hs hu
    let L : SignedMeasure (Y × Z) :=
      { measureOf' := fun w ↦
          if MeasurableSet w then ((smProd (smProd μ ν) ρ).map MeasurableEquiv.prodAssoc) (s ×ˢ w)
          else 0
        empty' := by simp
        not_measurable' := fun _ h ↦ by simp [h]
        m_iUnion' := fun f hf hdisj ↦ by
          have hmeas : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
          simp only [hmeas, ite_true, hf]
          rw [Set.prod_iUnion]
          exact ((smProd (smProd μ ν) ρ).map MeasurableEquiv.prodAssoc).m_iUnion
            (fun i ↦ hs.prod (hf i))
            (fun i j hij ↦ Set.disjoint_left.mpr fun p hp1 hp2 ↦
              Set.disjoint_left.mp (hdisj hij) hp1.2 hp2.2) }
    let R : SignedMeasure (Y × Z) := μ s • smProd ν ρ
    have hLR : L = R := by
      refine VectorMeasure.ext_of_generateFrom _ ?_ generateFrom_prod.symm isPiSystem_prod ?_
      · rintro _ ⟨t, ht, r, hr, rfl⟩
        have htr : MeasurableSet (t ×ˢ r) := ht.prod hr
        have hpre : MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ (t ×ˢ r)) = (s ×ˢ t) ×ˢ r := by
          ext ⟨⟨x, y⟩, z⟩
          simp [MeasurableEquiv.prodAssoc, and_assoc]
        simp only [L, R, VectorMeasure.coe_mk, htr, ite_true, smul_apply, smul_eq_mul]
        rw [VectorMeasure.map_apply _ MeasurableEquiv.prodAssoc.measurable (hs.prod htr), hpre,
          smProd_apply, smProd_apply, smProd_apply, mul_assoc]
      · have hpre : MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ (Set.univ : Set (Y × Z))) =
            (s ×ˢ Set.univ) ×ˢ Set.univ := by
          ext ⟨⟨x, y⟩, z⟩
          simp [MeasurableEquiv.prodAssoc]
        simp only [L, R, VectorMeasure.coe_mk, MeasurableSet.univ, ite_true,
          smul_apply, smul_eq_mul]
        rw [VectorMeasure.map_apply _ MeasurableEquiv.prodAssoc.measurable
            (hs.prod MeasurableSet.univ), hpre, smProd_apply, smProd_apply,
          ← Set.univ_prod_univ, smProd_apply, mul_assoc]
    have happly := congrArg (fun m : SignedMeasure (Y × Z) ↦ m u) hLR
    simpa [L, R, hu] using happly
  exact heq.symm

private lemma vectorMeasure_map_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : SignedMeasure X) {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  ext s hs
  rw [VectorMeasure.map_apply _ hg hs, VectorMeasure.map_apply _ hf (hg hs),
    VectorMeasure.map_apply _ (hg.comp hf) hs, Set.preimage_comp]

private lemma vectorMeasure_map_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : SignedMeasure X) {f : X → Y} (hf : Measurable f) :
    (μ + ν).map f = μ.map f + ν.map f := by
  ext s hs
  simp [VectorMeasure.map_apply _ hf hs]

private lemma vectorMeasure_map_smul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (r : ℝ) (μ : SignedMeasure X) {f : X → Y} (hf : Measurable f) :
    (r • μ).map f = r • μ.map f := by
  ext s hs
  simp [VectorMeasure.map_apply _ hf hs]

private lemma vectorMeasure_map_dirac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (x : X) (r : ℝ) {f : X → Y} (hf : Measurable f) :
    (VectorMeasure.dirac x r).map f = VectorMeasure.dirac (f x) r := by
  ext s hs
  rw [VectorMeasure.map_apply _ hf hs]
  by_cases hx : f x ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem (hf hs) hx, VectorMeasure.dirac_apply_of_mem hs hx]
  · rw [VectorMeasure.dirac_apply_of_notMem (by simpa using hx),
      VectorMeasure.dirac_apply_of_notMem hx]

private lemma smProd_map_left {X X' Y : Type*} [MeasurableSpace X] [MeasurableSpace X']
    [MeasurableSpace Y] (μ : SignedMeasure X) (ν : SignedMeasure Y) {f : X → X'}
    (hf : Measurable f) :
    smProd (μ.map f) ν = (smProd μ ν).map (Prod.map f id) := by
  apply smProd_eq_of_forall
  intro s t hs ht
  rw [VectorMeasure.map_apply _ (hf.prodMap measurable_id) (hs.prod ht)]
  have hpre : Prod.map f id ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ t := by ext ⟨x, y⟩; simp
  rw [hpre, smProd_apply, VectorMeasure.map_apply _ hf hs]

private lemma smProd_map_right {X Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Y'] (μ : SignedMeasure X) (ν : SignedMeasure Y) {g : Y → Y'}
    (hg : Measurable g) :
    smProd μ (ν.map g) = (smProd μ ν).map (Prod.map id g) := by
  apply smProd_eq_of_forall
  intro s t hs ht
  rw [VectorMeasure.map_apply _ (measurable_id.prodMap hg) (hs.prod ht)]
  have hpre : Prod.map id g ⁻¹' (s ×ˢ t) = s ×ˢ (g ⁻¹' t) := by ext ⟨x, y⟩; simp
  rw [hpre, smProd_apply, VectorMeasure.map_apply _ hg ht]

private lemma measurable_pi_add {ι : Type*} :
    Measurable (fun p : (ι → ℕ) × (ι → ℕ) ↦ p.1 + p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  have h1 : Measurable (fun p : (ι → ℕ) × (ι → ℕ) ↦ p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h2 : Measurable (fun p : (ι → ℕ) × (ι → ℕ) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact h1.add h2

private noncomputable def smConv {ι : Type*} (μ ν : SignedMeasure (ι → ℕ)) :
    SignedMeasure (ι → ℕ) :=
  (smProd μ ν).map (fun p ↦ p.1 + p.2)

private lemma smConv_assoc {ι : Type*} (a b c : SignedMeasure (ι → ℕ)) :
    smConv (smConv a b) c = smConv a (smConv b c) := by
  unfold smConv
  rw [smProd_map_left _ _ measurable_pi_add, smProd_map_right _ _ measurable_pi_add,
    vectorMeasure_map_comp _ (measurable_pi_add.prodMap measurable_id) measurable_pi_add,
    vectorMeasure_map_comp _ (measurable_id.prodMap measurable_pi_add) measurable_pi_add,
    ← smProd_assoc,
    vectorMeasure_map_comp _ MeasurableEquiv.prodAssoc.measurable
      (measurable_pi_add.comp (measurable_id.prodMap measurable_pi_add))]
  congr 1
  funext ⟨⟨x, y⟩, z⟩
  exact add_assoc x y z

private lemma smConv_comm {ι : Type*} (a b : SignedMeasure (ι → ℕ)) :
    smConv a b = smConv b a := by
  unfold smConv
  rw [← smProd_swap a b, vectorMeasure_map_comp _ measurable_swap measurable_pi_add]
  congr 1
  funext ⟨x, y⟩
  exact add_comm x y

private lemma smConv_dirac_zero_left {ι : Type*} (a : SignedMeasure (ι → ℕ)) :
    smConv (VectorMeasure.dirac 0 (1 : ℝ)) a = a := by
  unfold smConv
  rw [smProd_dirac_left, vectorMeasure_map_comp _ measurable_prodMk_left measurable_pi_add]
  have hid : ((fun p : (ι → ℕ) × (ι → ℕ) ↦ p.1 + p.2) ∘ Prod.mk 0) = id := by
    funext x
    exact zero_add x
  rw [hid, VectorMeasure.map_id]

private lemma smConv_dirac_zero_right {ι : Type*} (a : SignedMeasure (ι → ℕ)) :
    smConv a (VectorMeasure.dirac 0 (1 : ℝ)) = a := by
  rw [smConv_comm, smConv_dirac_zero_left]

private lemma smConv_add_left {ι : Type*} (a b c : SignedMeasure (ι → ℕ)) :
    smConv (a + b) c = smConv a c + smConv b c := by
  unfold smConv
  rw [smProd_add_left, vectorMeasure_map_add _ _ measurable_pi_add]

private lemma smConv_add_right {ι : Type*} (a b c : SignedMeasure (ι → ℕ)) :
    smConv a (b + c) = smConv a b + smConv a c := by
  unfold smConv
  rw [smProd_add_right, vectorMeasure_map_add _ _ measurable_pi_add]

private lemma smConv_zero_left {ι : Type*} (a : SignedMeasure (ι → ℕ)) :
    smConv 0 a = 0 := by
  unfold smConv
  rw [smProd_zero_left, VectorMeasure.map_zero]

private lemma smConv_zero_right {ι : Type*} (a : SignedMeasure (ι → ℕ)) :
    smConv a 0 = 0 := by
  unfold smConv
  rw [smProd_zero_right, VectorMeasure.map_zero]

private lemma smConv_smul_left {ι : Type*} (r : ℝ) (a b : SignedMeasure (ι → ℕ)) :
    smConv (r • a) b = r • smConv a b := by
  unfold smConv
  rw [smProd_smul_left, vectorMeasure_map_smul _ _ measurable_pi_add]

private lemma smConv_smul_right {ι : Type*} (r : ℝ) (a b : SignedMeasure (ι → ℕ)) :
    smConv a (r • b) = r • smConv a b := by
  unfold smConv
  rw [smProd_smul_right, vectorMeasure_map_smul _ _ measurable_pi_add]

private lemma smConv_dirac_dirac {ι : Type*} (α β : ι → ℕ) :
    smConv (VectorMeasure.dirac α (1 : ℝ)) (VectorMeasure.dirac β (1 : ℝ)) =
      VectorMeasure.dirac (α + β) (1 : ℝ) := by
  unfold smConv
  rw [smProd_dirac_left, vectorMeasure_map_comp _ measurable_prodMk_left measurable_pi_add,
    vectorMeasure_map_dirac _ _ (measurable_pi_add.comp measurable_prodMk_left)]
  rfl

/-! ## Lemma `lem:RAlgSigma`: `𝒮(ℕ^(Σ*))` as an `ℝ`-Algebra -/

/-- The space `𝒮(ℕ^(Σ*))` of finite signed measures on `ℕ^(Σ*)` with convolution `&`. -/
@[ext]
structure SignedMultisetMeasure (Γ : Type*) where
  /-- Underlying Mathlib signed measure on `ℕ^(Σ*)`. -/
  toSignedMeasure : SignedMeasure (FreeMonoid Γ → ℕ)

namespace SignedMultisetMeasure

variable {Γ : Type*}

/-- Pointwise zero signed measure. -/
instance : Zero (SignedMultisetMeasure Γ) := ⟨⟨0⟩⟩

/-- Pointwise addition of signed measures. -/
instance : Add (SignedMultisetMeasure Γ) := ⟨fun μ ν ↦ ⟨μ.toSignedMeasure + ν.toSignedMeasure⟩⟩

/-- Pointwise negation of signed measures. -/
instance : Neg (SignedMultisetMeasure Γ) := ⟨fun μ ↦ ⟨-μ.toSignedMeasure⟩⟩

/-- Pointwise subtraction of signed measures. -/
instance : Sub (SignedMultisetMeasure Γ) := ⟨fun μ ν ↦ ⟨μ.toSignedMeasure - ν.toSignedMeasure⟩⟩

/-- Scalar multiplication by `ℕ`. -/
instance : SMul ℕ (SignedMultisetMeasure Γ) := ⟨fun n μ ↦ ⟨n • μ.toSignedMeasure⟩⟩

/-- Scalar multiplication by `ℤ`. -/
instance : SMul ℤ (SignedMultisetMeasure Γ) := ⟨fun n μ ↦ ⟨n • μ.toSignedMeasure⟩⟩

/-- Scalar multiplication by `ℝ`. -/
instance : SMul ℝ (SignedMultisetMeasure Γ) := ⟨fun r μ ↦ ⟨r • μ.toSignedMeasure⟩⟩

/-- Additive commutative group structure on `SignedMultisetMeasure Γ`. -/
instance : AddCommGroup (SignedMultisetMeasure Γ) where
  add_assoc a b c := by apply SignedMultisetMeasure.ext; exact add_assoc _ _ _
  zero_add a := by apply SignedMultisetMeasure.ext; exact zero_add _
  add_zero a := by apply SignedMultisetMeasure.ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by apply SignedMultisetMeasure.ext; exact zero_nsmul _
  nsmul_succ n a := by apply SignedMultisetMeasure.ext; exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' a := by apply SignedMultisetMeasure.ext; exact zero_zsmul _
  zsmul_succ' n a := by
    apply SignedMultisetMeasure.ext
    change (Int.ofNat n.succ) • a.toSignedMeasure =
      (Int.ofNat n) • a.toSignedMeasure + a.toSignedMeasure
    simp [add_zsmul, add_comm]
  zsmul_neg' n a := by
    apply SignedMultisetMeasure.ext
    change (Int.negSucc n) • a.toSignedMeasure = -((n + 1 : ℤ) • a.toSignedMeasure)
    rw [Int.negSucc_eq, neg_zsmul]
  neg_add_cancel a := by apply SignedMultisetMeasure.ext; exact neg_add_cancel _
  add_comm a b := by apply SignedMultisetMeasure.ext; exact add_comm _ _
  sub_eq_add_neg a b := by apply SignedMultisetMeasure.ext; exact sub_eq_add_neg _ _

/-- `ℝ`-vector space structure on `SignedMultisetMeasure Γ`. -/
instance : Module ℝ (SignedMultisetMeasure Γ) where
  one_smul a := by apply SignedMultisetMeasure.ext; exact one_smul ℝ _
  mul_smul r s a := by apply SignedMultisetMeasure.ext; exact mul_smul r s _
  smul_zero r := by apply SignedMultisetMeasure.ext; exact smul_zero r
  smul_add r a b := by apply SignedMultisetMeasure.ext; exact smul_add r _ _
  add_smul r s a := by apply SignedMultisetMeasure.ext; exact add_smul r s _
  zero_smul a := by apply SignedMultisetMeasure.ext; exact zero_smul ℝ _

@[simp] theorem toSignedMeasure_zero : (0 : SignedMultisetMeasure Γ).toSignedMeasure = 0 := rfl
@[simp] theorem toSignedMeasure_add (μ ν : SignedMultisetMeasure Γ) :
    (μ + ν).toSignedMeasure = μ.toSignedMeasure + ν.toSignedMeasure := rfl
@[simp] theorem toSignedMeasure_neg (μ : SignedMultisetMeasure Γ) :
    (-μ).toSignedMeasure = -μ.toSignedMeasure := rfl
@[simp] theorem toSignedMeasure_sub (μ ν : SignedMultisetMeasure Γ) :
    (μ - ν).toSignedMeasure = μ.toSignedMeasure - ν.toSignedMeasure := rfl
@[simp] theorem toSignedMeasure_smul (r : ℝ) (μ : SignedMultisetMeasure Γ) :
    (r • μ).toSignedMeasure = r • μ.toSignedMeasure := rfl

/-- Dirac (point mass) signed measure `δ_α` on a multiset `α ∈ ℕ^(Σ*)`. -/
noncomputable def dirac (α : FreeMonoid Γ → ℕ) : SignedMultisetMeasure Γ :=
  ⟨VectorMeasure.dirac α (1 : ℝ)⟩

/-- Nondeterministic choice convolution `μ & ν = (μ ⊗ ν) ∘ (⊎)⁻¹`. -/
noncomputable def conv (μ ν : SignedMultisetMeasure Γ) : SignedMultisetMeasure Γ :=
  ⟨smConv μ.toSignedMeasure ν.toSignedMeasure⟩

/-- **Lemma `lem:RAlgSigma` (`main.tex:201-204`, ring structure)**:
`(𝒮(ℕ^(Σ*)), +, -, 0, &, δ_{∅})` is a commutative unital associative ring. -/
noncomputable instance instCommRing : CommRing (SignedMultisetMeasure Γ) where
  mul := conv
  one := dirac 0
  mul_assoc a b c := by
    apply SignedMultisetMeasure.ext
    exact smConv_assoc a.toSignedMeasure b.toSignedMeasure c.toSignedMeasure
  one_mul a := by
    apply SignedMultisetMeasure.ext
    exact smConv_dirac_zero_left a.toSignedMeasure
  mul_comm a b := by
    apply SignedMultisetMeasure.ext
    exact smConv_comm a.toSignedMeasure b.toSignedMeasure
  mul_one a := by
    apply SignedMultisetMeasure.ext
    exact smConv_dirac_zero_right a.toSignedMeasure
  left_distrib a b c := by
    apply SignedMultisetMeasure.ext
    exact smConv_add_right a.toSignedMeasure b.toSignedMeasure c.toSignedMeasure
  right_distrib a b c := by
    apply SignedMultisetMeasure.ext
    exact smConv_add_left a.toSignedMeasure b.toSignedMeasure c.toSignedMeasure
  zero_mul a := by
    apply SignedMultisetMeasure.ext
    exact smConv_zero_left a.toSignedMeasure
  mul_zero a := by
    apply SignedMultisetMeasure.ext
    exact smConv_zero_right a.toSignedMeasure

/-- **Lemma `lem:RAlgSigma` (`main.tex:201-204`, `ℝ`-algebra structure)**:
`SignedMultisetMeasure Γ` is a commutative unital associative `ℝ`-algebra. -/
noncomputable instance instAlgebra : Algebra ℝ (SignedMultisetMeasure Γ) :=
  Algebra.ofModule
    (fun r a b ↦ by
      apply SignedMultisetMeasure.ext
      exact smConv_smul_left r a.toSignedMeasure b.toSignedMeasure)
    (fun r a b ↦ by
      apply SignedMultisetMeasure.ext
      exact smConv_smul_right r a.toSignedMeasure b.toSignedMeasure)

/-- Convolution of two Dirac measures is the Dirac measure on the sum of multisets. -/
theorem dirac_mul_dirac (α β : FreeMonoid Γ → ℕ) :
    dirac α * dirac β = dirac (α + β) := by
  apply SignedMultisetMeasure.ext
  exact smConv_dirac_dirac α β

/-- `dirac 0 = 1`. -/
@[simp]
theorem dirac_zero : (dirac 0 : SignedMultisetMeasure Γ) = 1 := rfl

/-- Underlying signed measure of `dirac α`. -/
@[simp]
theorem toSignedMeasure_dirac (α : FreeMonoid Γ → ℕ) :
    (dirac α).toSignedMeasure = VectorMeasure.dirac α (1 : ℝ) := by rfl

/-- Underlying signed measure of `1`. -/
@[simp]
theorem toSignedMeasure_one :
    (1 : SignedMultisetMeasure Γ).toSignedMeasure = VectorMeasure.dirac 0 (1 : ℝ) := by rfl

/-- Underlying signed measure of `μ * ν`. -/
theorem toSignedMeasure_mul (μ ν : SignedMultisetMeasure Γ) :
    (μ * ν).toSignedMeasure =
      (μ.toSignedMeasure.prod ν.toSignedMeasure (ContinuousLinearMap.mul ℝ ℝ)).map
        (fun p ↦ p.1 + p.2) := by rfl

/-- Every `SignedMultisetMeasure` has finite variation measure. -/
theorem isFiniteMeasure_variation (μ : SignedMultisetMeasure Γ) :
    IsFiniteMeasure μ.toSignedMeasure.variation :=
  signedMeasure_isFiniteVariation μ.toSignedMeasure

/-- Total mass of a convolution equals the product of total masses. -/
theorem mul_apply_univ (μ ν : SignedMultisetMeasure Γ) :
    (μ * ν).toSignedMeasure Set.univ =
      μ.toSignedMeasure Set.univ * ν.toSignedMeasure Set.univ := by
  change ((smProd μ.toSignedMeasure ν.toSignedMeasure).map (fun p ↦ p.1 + p.2)) Set.univ = _
  rw [VectorMeasure.map_apply _ measurable_pi_add MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, smProd_apply]

/-- Evaluation of a scalar `algebraMap ℝ _ r` on a measurable set. -/
theorem algebraMap_apply (r : ℝ) {s : Set (FreeMonoid Γ → ℕ)}
    (hs : MeasurableSet s) :
    (algebraMap ℝ (SignedMultisetMeasure Γ) r).toSignedMeasure s =
      Set.indicator s (fun _ ↦ r) 0 := by
  rw [Algebra.algebraMap_eq_smul_one, toSignedMeasure_smul, smul_apply, smul_eq_mul]
  by_cases h0 : (0 : FreeMonoid Γ → ℕ) ∈ s
  · rw [Set.indicator_of_mem h0]
    change r * VectorMeasure.dirac (0 : FreeMonoid Γ → ℕ) (1 : ℝ) s = r
    rw [VectorMeasure.dirac_apply_of_mem hs h0, mul_one]
  · rw [Set.indicator_of_notMem h0]
    change r * VectorMeasure.dirac (0 : FreeMonoid Γ → ℕ) (1 : ℝ) s = 0
    rw [VectorMeasure.dirac_apply_of_notMem h0, mul_zero]

/-- `toSignedMeasure` commutes with finite sums. -/
theorem toSignedMeasure_sum {ι : Type*} (F : Finset ι) (f : ι → SignedMultisetMeasure Γ) :
    (∑ i ∈ F, f i).toSignedMeasure = ∑ i ∈ F, (f i).toSignedMeasure := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih => simp [Finset.sum_insert ha, ih]

/-- Extend a function on `A.carrier` to `FreeMonoid Γ → ℕ` by `0` outside `A.carrier`. -/
noncomputable def extendZero (A : FiniteTree Γ) (f : A.carrier → ℕ) :
    FreeMonoid Γ → ℕ := by
  classical exact fun w ↦ if hw : w ∈ A.carrier then f ⟨w, hw⟩ else 0

/-- Evaluation of `extendZero A f` on `w ∈ A.carrier`. -/
@[simp]
theorem extendZero_apply_of_mem (A : FiniteTree Γ) (f : A.carrier → ℕ)
    {w : FreeMonoid Γ} (hw : w ∈ A.carrier) :
    extendZero A f w = f ⟨w, hw⟩ := by
  classical
  change (if hw' : w ∈ A.carrier then f ⟨w, hw'⟩ else 0) = _
  simp [hw]

/-- The finite set of all decompositions `β : A → ℕ` with `β x ≤ α x` for all `x ∈ A`. -/
noncomputable def subMultisets (A : FiniteTree Γ) (α : FreeMonoid Γ → ℕ) :
    Finset (A.carrier → ℕ) := by
  classical exact Fintype.piFinset fun x : A.carrier ↦ Finset.range (α x.1 + 1)

/-- Membership in `subMultisets A α` holds iff `β x ≤ α x` for every `x ∈ A`. -/
theorem mem_subMultisets_iff {A : FiniteTree Γ} {α : FreeMonoid Γ → ℕ}
    {β : A.carrier → ℕ} :
    β ∈ subMultisets A α ↔ ∀ x : A.carrier, β x ≤ α x.1 := by
  classical
  simp [subMultisets, Fintype.mem_piFinset]

/-- **Cylinder convolution identity (`eq:blah1`, `main.tex:512`)** generalized to any finite tree
`A`: `(μ & ν)([α]_A) = ∑_{β ≤ α on A} μ([β]_A) · ν([α - β]_A)`. -/
theorem mul_apply_cylinderSet
    (μ ν : SignedMultisetMeasure Γ) (A : FiniteTree Γ) (α : FreeMonoid Γ → ℕ) :
    (μ * ν).toSignedMeasure (cylinderSet A α) =
      ∑ β ∈ subMultisets A α,
        μ.toSignedMeasure (cylinderSet A (extendZero A β)) *
        ν.toSignedMeasure (cylinderSet A (extendZero A (fun x ↦ α x.1 - β x))) := by
  classical
  change ((smProd μ.toSignedMeasure ν.toSignedMeasure).map (fun p ↦ p.1 + p.2))
      (cylinderSet A α) = _
  rw [VectorMeasure.map_apply _ measurable_pi_add (measurableSet_cylinderSet A α)]
  have hpre : (fun p : (FreeMonoid Γ → ℕ) × (FreeMonoid Γ → ℕ) ↦ p.1 + p.2) ⁻¹'
      cylinderSet A α =
      ⋃ β ∈ subMultisets A α,
        cylinderSet A (extendZero A β) ×ˢ
        cylinderSet A (extendZero A (fun x ↦ α x.1 - β x)) := by
    ext ⟨γ₁, γ₂⟩
    simp only [Set.mem_preimage, mem_cylinderSet_iff, Pi.add_apply, Set.mem_iUnion,
      Set.mem_prod, mem_subMultisets_iff]
    constructor
    · intro h
      refine ⟨fun x ↦ γ₁ x.1, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hx := h x.1 x.2
        dsimp only
        omega
      · simp [extendZero, hx]
      · have hx' := h x hx
        simp only [extendZero, hx, dite_true]
        omega
    · rintro ⟨β, hβ, h1, h2⟩ x hx
      have e1 := h1 x hx
      have e2 := h2 x hx
      simp only [extendZero, hx, dite_true] at e1 e2
      have hle : β ⟨x, hx⟩ ≤ α x := hβ ⟨x, hx⟩
      omega
  rw [hpre]
  have hdisj : Set.PairwiseDisjoint (subMultisets A α : Set (A.carrier → ℕ))
      (fun β ↦ cylinderSet A (extendZero A β) ×ˢ
        cylinderSet A (extendZero A (fun x ↦ α x.1 - β x))) := by
    intro β₁ _ β₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨γ₁, γ₂⟩ ⟨h1a, _⟩ ⟨h2a, _⟩
    apply hne
    funext x
    have e1 := (mem_cylinderSet_iff.mp h1a) x.1 x.2
    have e2 := (mem_cylinderSet_iff.mp h2a) x.1 x.2
    simp only [extendZero, x.2, dite_true] at e1 e2
    exact e1.symm.trans e2
  rw [VectorMeasure.of_biUnion_finset hdisj (fun β _ ↦
    (measurableSet_cylinderSet A _).prod (measurableSet_cylinderSet A _))]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  exact smProd_apply _ _

/-- **Depth-`n` cylinder convolution identity (`eq:blah1`, `main.tex:512`)**. -/
theorem mul_apply_depthCylinder [Fintype Γ]
    (μ ν : SignedMultisetMeasure Γ) (n : ℕ) (α : FreeMonoid Γ → ℕ) :
    (μ * ν).toSignedMeasure (depthCylinder n α) =
      ∑ β ∈ subMultisets (FiniteTree.ltLen n) α,
        μ.toSignedMeasure (depthCylinder n (extendZero (FiniteTree.ltLen n) β)) *
        ν.toSignedMeasure (depthCylinder n (extendZero (FiniteTree.ltLen n)
          (fun x ↦ α x.1 - β x))) := by
  simp_rw [depthCylinder_eq_cylinderSet]
  exact mul_apply_cylinderSet μ ν (FiniteTree.ltLen n) α

end SignedMultisetMeasure

/-! ## Probability Measures on Multisets `𝒟(ℕ^(Σ*))` -/

/-- The space `𝒟(ℕ^(Σ*))` of probability measures on `ℕ^(Σ*)`. -/
@[ext]
structure ProbMultisetMeasure (Γ : Type*) where
  /-- Underlying probability measure on `ℕ^(Σ*)`. -/
  toMeasure : Measure (FreeMonoid Γ → ℕ)
  /-- Proof that `toMeasure` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure toMeasure

attribute [instance] ProbMultisetMeasure.isProbabilityMeasure

namespace ProbMultisetMeasure

variable {Γ : Type*}

/-- Canonical embedding `𝒟(ℕ^(Σ*)) ↪ 𝒮(ℕ^(Σ*))`. -/
noncomputable def toSigned (μ : ProbMultisetMeasure Γ) : SignedMultisetMeasure Γ :=
  ⟨μ.toMeasure.toSignedMeasure⟩

/-- The embedding `𝒟(ℕ^(Σ*)) ↪ 𝒮(ℕ^(Σ*))` is injective. -/
theorem toSigned_injective : Function.Injective (toSigned (Γ := Γ)) := by
  intro μ ν h
  ext s hs
  have h' : μ.toMeasure.toSignedMeasure = ν.toMeasure.toSignedMeasure :=
    congrArg SignedMultisetMeasure.toSignedMeasure h
  rw [Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp h']

/-- Every probability measure has total mass `1` as a signed measure. -/
@[simp]
theorem toSigned_apply_univ (μ : ProbMultisetMeasure Γ) :
    μ.toSigned.toSignedMeasure Set.univ = 1 := by
  simp [toSigned, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
    measureReal_def, measure_univ]

/-- Evaluation of `μ.toSigned` on a measurable set is `μ.toMeasure.real s`. -/
theorem toSigned_apply_measurable (μ : ProbMultisetMeasure Γ) {s : Set (FreeMonoid Γ → ℕ)}
    (hs : MeasurableSet s) :
    μ.toSigned.toSignedMeasure s = μ.toMeasure.real s :=
  Measure.toSignedMeasure_apply_measurable hs

/-- Dirac probability measure `δ_α ∈ 𝒟(ℕ^(Σ*))`. -/
noncomputable def dirac (α : FreeMonoid Γ → ℕ) : ProbMultisetMeasure Γ where
  toMeasure := Measure.dirac α
  isProbabilityMeasure := Measure.dirac.isProbabilityMeasure

/-- `toSigned` sends `ProbMultisetMeasure.dirac α` to `SignedMultisetMeasure.dirac α`. -/
@[simp]
theorem toSigned_dirac (α : FreeMonoid Γ → ℕ) :
    (dirac α).toSigned = SignedMultisetMeasure.dirac α := by
  apply SignedMultisetMeasure.ext
  ext s hs
  rw [toSigned_apply_measurable _ hs]
  change (Measure.dirac α).real s = VectorMeasure.dirac α (1 : ℝ) s
  by_cases hα : α ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem hs hα, measureReal_def, Measure.dirac_apply' _ hs,
      Set.indicator_of_mem hα, Pi.one_apply, ENNReal.toReal_one]
  · rw [VectorMeasure.dirac_apply_of_notMem hα, measureReal_def, Measure.dirac_apply' _ hs,
      Set.indicator_of_notMem hα, ENNReal.toReal_zero]

/-- Convolution of probability measures on `ℕ^(Σ*)`. -/
noncomputable def conv (μ ν : ProbMultisetMeasure Γ) : ProbMultisetMeasure Γ where
  toMeasure := (μ.toMeasure.prod ν.toMeasure).map (fun p ↦ p.1 + p.2)
  isProbabilityMeasure :=
    (Measure.isProbabilityMeasure_map_iff measurable_pi_add.aemeasurable).mpr inferInstance

/-- `toSigned` preserves convolution `&`. -/
theorem toSigned_conv (μ ν : ProbMultisetMeasure Γ) :
    (conv μ ν).toSigned = μ.toSigned * ν.toSigned := by
  apply SignedMultisetMeasure.ext
  have hprod : (μ.toMeasure.prod ν.toMeasure).toSignedMeasure =
      smProd μ.toMeasure.toSignedMeasure ν.toMeasure.toSignedMeasure := by
    symm
    apply smProd_eq_of_forall
    intro s t hs ht
    rw [Measure.toSignedMeasure_apply_measurable (hs.prod ht),
      Measure.toSignedMeasure_apply_measurable hs,
      Measure.toSignedMeasure_apply_measurable ht,
      measureReal_def, measureReal_def, measureReal_def,
      Measure.prod_prod, ENNReal.toReal_mul]
  ext s hs
  rw [toSigned_apply_measurable _ hs]
  change ((μ.toMeasure.prod ν.toMeasure).map (fun p ↦ p.1 + p.2)).real s =
    ((smProd μ.toMeasure.toSignedMeasure ν.toMeasure.toSignedMeasure).map
      (fun p ↦ p.1 + p.2)) s
  rw [VectorMeasure.map_apply _ measurable_pi_add hs, ← hprod,
    Measure.toSignedMeasure_apply_measurable (measurable_pi_add hs),
    measureReal_def, Measure.map_apply measurable_pi_add hs, measureReal_def]

private lemma measure_finset_sum_apply {X ι : Type*} [MeasurableSpace X]
    (F : Finset ι) (m : ι → Measure X) (s : Set X) :
    (∑ i ∈ F, m i) s = ∑ i ∈ F, m i s := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih => simp [Finset.sum_insert ha, ih]

private lemma vectorMeasure_finset_sum_apply {X ι : Type*} [MeasurableSpace X]
    (F : Finset ι) (m : ι → SignedMeasure X) (s : Set X) :
    (∑ i ∈ F, m i) s = ∑ i ∈ F, m i s := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih => simp [Finset.sum_insert ha, add_apply, ih]

/-- Finite convex combination of probability measures in `𝒟(ℕ^(Σ*))`. -/
noncomputable def finsetMix {ι : Type*} (F : Finset ι) (w : ι → ℝ)
    (hw_nonneg : ∀ i ∈ F, 0 ≤ w i) (hw_sum : ∑ i ∈ F, w i = 1)
    (μ : ι → ProbMultisetMeasure Γ) : ProbMultisetMeasure Γ where
  toMeasure := ∑ i ∈ F, ENNReal.ofReal (w i) • (μ i).toMeasure
  isProbabilityMeasure := by
    constructor
    rw [measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hw_nonneg, hw_sum, ENNReal.ofReal_one]

/-- `toSigned` preserves finite convex combinations. -/
theorem toSigned_finsetMix {ι : Type*} (F : Finset ι) (w : ι → ℝ)
    (hw_nonneg : ∀ i ∈ F, 0 ≤ w i) (hw_sum : ∑ i ∈ F, w i = 1)
    (μ : ι → ProbMultisetMeasure Γ) :
    (finsetMix F w hw_nonneg hw_sum μ).toSigned = ∑ i ∈ F, w i • (μ i).toSigned := by
  apply SignedMultisetMeasure.ext
  ext s hs
  rw [toSigned_apply_measurable _ hs, SignedMultisetMeasure.toSignedMeasure_sum,
    vectorMeasure_finset_sum_apply]
  have hrhs : ∑ i ∈ F, (w i • (μ i).toSigned).toSignedMeasure s =
      ∑ i ∈ F, w i * (μ i).toMeasure.real s := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [toSigned_apply_measurable _ hs]
  rw [hrhs, finsetMix, measureReal_def, measure_finset_sum_apply]
  rw [ENNReal.toReal_sum (fun i _ ↦ by
    simp only [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hw_nonneg i hi), measureReal_def]

end ProbMultisetMeasure

/-! ## Lemma `lem:RAlgS`: `𝒮(ℕ^S)` as an `ℝ`-Algebra Naturally Isomorphic to `ℝ[S]` -/

/-- The space `𝒮(ℕ^S)` of finitely supported finite signed measures on `ℕ^S` (for finite `S`). -/
@[ext]
structure FiniteSupportSignedMeasure (S : Type*) [Fintype S] where
  /-- Underlying Mathlib signed measure on `S → ℕ`. -/
  toSignedMeasure : SignedMeasure (S → ℕ)
  /-- Finite support condition: only finitely many multisets carry nonzero mass. -/
  finite_support : { m : S → ℕ | toSignedMeasure {m} ≠ 0 }.Finite

namespace FiniteSupportSignedMeasure

section
variable {S T : Type*} [Fintype S] [Fintype T]

/-- Every subset of `S → ℕ` is measurable when `S` is finite. -/
private lemma discrete_measurableSet {U : Type*} [Finite U] (B : Set (U → ℕ)) :
    MeasurableSet B := by
  have : DiscreteMeasurableSpace (U → ℕ) := inferInstance
  exact MeasurableSet.of_discrete

/-- For a finitely supported signed measure on `S → ℕ`, the measure of any set `B` is the finite
sum of singleton masses over `m ∈ supp ∩ B`. -/
theorem apply_eq_sum (μ : FiniteSupportSignedMeasure S) (B : Set (S → ℕ)) :
    μ.toSignedMeasure B =
      ∑ m ∈ μ.finite_support.toFinset, Set.indicator B (fun x ↦ μ.toSignedMeasure {x}) m := by
  classical
  let F := μ.finite_support.toFinset
  have hdecomp : B = (B ∩ (F : Set (S → ℕ))) ∪ (B \ (F : Set (S → ℕ))) := by
    ext m; by_cases h : m ∈ F <;> simp
  have hdisj : Disjoint (B ∩ (F : Set (S → ℕ))) (B \ (F : Set (S → ℕ))) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  conv_lhs => rw [hdecomp]
  rw [μ.toSignedMeasure.of_union hdisj (discrete_measurableSet _) (discrete_measurableSet _)]
  have hzero : μ.toSignedMeasure (B \ (F : Set (S → ℕ))) = 0 := by
    let D : Set (S → ℕ) := B \ (F : Set (S → ℕ))
    have : Countable D := inferInstance
    have hu : D = ⋃ m : D, ({m.1} : Set (S → ℕ)) := by ext x; simp
    change μ.toSignedMeasure D = 0
    rw [hu, μ.toSignedMeasure.of_disjoint_iUnion
      (fun m : D ↦ discrete_measurableSet ({m.1} : Set (S → ℕ)))
      (fun a b hab ↦ Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hab))]
    have h0 : ∀ m : D, μ.toSignedMeasure {m.1} = 0 := by
      intro m
      by_contra hne
      exact m.2.2 (μ.finite_support.mem_toFinset.mpr hne)
    simp [h0]
  rw [hzero, add_zero]
  have hfin : B ∩ (F : Set (S → ℕ)) = ⋃ m ∈ F.filter (· ∈ B), ({m} : Set (S → ℕ)) := by
    ext x; simp [and_comm]
  conv_lhs => rw [hfin]
  rw [VectorMeasure.of_biUnion_finset
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ discrete_measurableSet _), Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : m ∈ B <;> simp [hm]

/-- Extensionality on singletons for `FiniteSupportSignedMeasure S`. -/
theorem ext_singleton {μ ν : FiniteSupportSignedMeasure S}
    (h : ∀ m : S → ℕ, μ.toSignedMeasure {m} = ν.toSignedMeasure {m}) : μ = ν := by
  apply FiniteSupportSignedMeasure.ext
  ext B _
  rw [μ.apply_eq_sum B, ν.apply_eq_sum B]
  classical
  let U := μ.finite_support.toFinset ∪ ν.finite_support.toFinset
  have h1 : ∑ m ∈ μ.finite_support.toFinset, Set.indicator B (fun x ↦ μ.toSignedMeasure {x}) m =
      ∑ m ∈ U, Set.indicator B (fun x ↦ μ.toSignedMeasure {x}) m := by
    refine Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ ?_
    have hm0 : μ.toSignedMeasure {m} = 0 := by
      by_contra hne
      exact hm (μ.finite_support.mem_toFinset.mpr hne)
    by_cases hB : m ∈ B <;> simp [hB, hm0]
  have h2 : ∑ m ∈ ν.finite_support.toFinset, Set.indicator B (fun x ↦ ν.toSignedMeasure {x}) m =
      ∑ m ∈ U, Set.indicator B (fun x ↦ ν.toSignedMeasure {x}) m := by
    refine Finset.sum_subset Finset.subset_union_right fun m _ hm ↦ ?_
    have hm0 : ν.toSignedMeasure {m} = 0 := by
      by_contra hne
      exact hm (ν.finite_support.mem_toFinset.mpr hne)
    by_cases hB : m ∈ B <;> simp [hB, hm0]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun m _ ↦ by
    by_cases hB : m ∈ B <;> simp [hB, h m]

/-- Zero finitely supported signed measure. -/
instance : Zero (FiniteSupportSignedMeasure S) := ⟨⟨0, by simp⟩⟩

/-- Addition of finitely supported signed measures. -/
instance : Add (FiniteSupportSignedMeasure S) :=
  ⟨fun μ ν ↦ ⟨μ.toSignedMeasure + ν.toSignedMeasure,
    (μ.finite_support.union ν.finite_support).subset fun m hm ↦ by
      simp only [Set.mem_ofPred_eq, add_apply] at hm
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hm (by simp [h.1, h.2])⟩⟩

/-- Negation of finitely supported signed measures. -/
instance : Neg (FiniteSupportSignedMeasure S) :=
  ⟨fun μ ↦ ⟨-μ.toSignedMeasure, by simpa using μ.finite_support⟩⟩

/-- Subtraction of finitely supported signed measures. -/
instance : Sub (FiniteSupportSignedMeasure S) :=
  ⟨fun μ ν ↦ ⟨μ.toSignedMeasure - ν.toSignedMeasure,
    (μ.finite_support.union ν.finite_support).subset fun m hm ↦ by
      simp only [Set.mem_ofPred_eq, sub_apply] at hm
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hm (by simp [h.1, h.2])⟩⟩

/-- `ℕ`-scalar multiplication. -/
instance : SMul ℕ (FiniteSupportSignedMeasure S) :=
  ⟨fun n μ ↦ ⟨n • μ.toSignedMeasure,
    μ.finite_support.subset fun m hm ↦ by
      simp only [Set.mem_ofPred_eq, smul_apply] at hm
      intro h0
      exact hm (by simp [h0])⟩⟩

/-- `ℤ`-scalar multiplication. -/
instance : SMul ℤ (FiniteSupportSignedMeasure S) :=
  ⟨fun n μ ↦ ⟨n • μ.toSignedMeasure,
    μ.finite_support.subset fun m hm ↦ by
      simp only [Set.mem_ofPred_eq, smul_apply] at hm
      intro h0
      exact hm (by simp [h0])⟩⟩

/-- `ℝ`-scalar multiplication. -/
instance : SMul ℝ (FiniteSupportSignedMeasure S) :=
  ⟨fun r μ ↦ ⟨r • μ.toSignedMeasure,
    μ.finite_support.subset fun m hm ↦ by
      simp only [Set.mem_ofPred_eq, smul_apply] at hm
      intro h0
      exact hm (by simp [h0])⟩⟩

/-- `AddCommGroup` structure on `FiniteSupportSignedMeasure S`. -/
instance : AddCommGroup (FiniteSupportSignedMeasure S) where
  add_assoc a b c := by apply FiniteSupportSignedMeasure.ext; exact add_assoc _ _ _
  zero_add a := by apply FiniteSupportSignedMeasure.ext; exact zero_add _
  add_zero a := by apply FiniteSupportSignedMeasure.ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by apply FiniteSupportSignedMeasure.ext; exact zero_nsmul _
  nsmul_succ n a := by apply FiniteSupportSignedMeasure.ext; exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' a := by apply FiniteSupportSignedMeasure.ext; exact zero_zsmul _
  zsmul_succ' n a := by
    apply FiniteSupportSignedMeasure.ext
    change (Int.ofNat n.succ) • a.toSignedMeasure =
      (Int.ofNat n) • a.toSignedMeasure + a.toSignedMeasure
    simp [add_zsmul, add_comm]
  zsmul_neg' n a := by
    apply FiniteSupportSignedMeasure.ext
    change (Int.negSucc n) • a.toSignedMeasure = -((n + 1 : ℤ) • a.toSignedMeasure)
    rw [Int.negSucc_eq, neg_zsmul]
  neg_add_cancel a := by apply FiniteSupportSignedMeasure.ext; exact neg_add_cancel _
  add_comm a b := by apply FiniteSupportSignedMeasure.ext; exact add_comm _ _
  sub_eq_add_neg a b := by apply FiniteSupportSignedMeasure.ext; exact sub_eq_add_neg _ _

/-- `ℝ`-module structure on `FiniteSupportSignedMeasure S`. -/
instance : Module ℝ (FiniteSupportSignedMeasure S) where
  one_smul a := by apply FiniteSupportSignedMeasure.ext; exact one_smul ℝ _
  mul_smul r s a := by apply FiniteSupportSignedMeasure.ext; exact mul_smul r s _
  smul_zero r := by apply FiniteSupportSignedMeasure.ext; exact smul_zero r
  smul_add r a b := by apply FiniteSupportSignedMeasure.ext; exact smul_add r _ _
  add_smul r s a := by apply FiniteSupportSignedMeasure.ext; exact add_smul r s _
  zero_smul a := by apply FiniteSupportSignedMeasure.ext; exact zero_smul ℝ _

/-- Dirac measure `δ_m ∈ 𝒮(ℕ^S)`. -/
noncomputable def dirac (m : S → ℕ) : FiniteSupportSignedMeasure S where
  toSignedMeasure := VectorMeasure.dirac m (1 : ℝ)
  finite_support := (Set.finite_singleton m).subset fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx
    by_contra hne
    have hnot : m ∉ ({x} : Set (S → ℕ)) := fun h ↦ hne (Set.mem_singleton_iff.mp h).symm
    exact hx (VectorMeasure.dirac_apply_of_notMem hnot)

/-- Explicit discrete convolution formula on `S → ℕ` for any set `B`. -/
private lemma discrete_conv_apply (μ ν : FiniteSupportSignedMeasure S) (B : Set (S → ℕ)) :
    smConv μ.toSignedMeasure ν.toSignedMeasure B =
      ∑ m ∈ μ.finite_support.toFinset, ∑ ℓ ∈ ν.finite_support.toFinset,
        Set.indicator B (fun _ ↦ μ.toSignedMeasure {m} * ν.toSignedMeasure {ℓ}) (m + ℓ) := by
  classical
  unfold smConv
  rw [VectorMeasure.map_apply _ measurable_pi_add (discrete_measurableSet B)]
  let F := μ.finite_support.toFinset
  let G := ν.finite_support.toFinset
  have hsplit : smProd μ.toSignedMeasure ν.toSignedMeasure =
      ∑ p ∈ F ×ˢ G, (μ.toSignedMeasure {p.1} * ν.toSignedMeasure {p.2}) •
        VectorMeasure.dirac p (1 : ℝ) := by
    apply smProd_eq_of_forall
    intro A C hA hC
    rw [μ.apply_eq_sum A, ν.apply_eq_sum C,
      ProbMultisetMeasure.vectorMeasure_finset_sum_apply, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
    by_cases hm : m ∈ A <;> by_cases hℓ : ℓ ∈ C
    · have hmem : (m, ℓ) ∈ A ×ˢ C := ⟨hm, hℓ⟩
      rw [VectorMeasure.dirac_apply_of_mem (hA.prod hC) hmem, mul_one,
        Set.indicator_of_mem hm, Set.indicator_of_mem hℓ]
    · have hnot : (m, ℓ) ∉ A ×ˢ C := fun h ↦ hℓ h.2
      rw [VectorMeasure.dirac_apply_of_notMem hnot, mul_zero,
        Set.indicator_of_notMem hℓ, mul_zero]
    · have hnot : (m, ℓ) ∉ A ×ˢ C := fun h ↦ hm h.1
      rw [VectorMeasure.dirac_apply_of_notMem hnot, mul_zero,
        Set.indicator_of_notMem hm, zero_mul]
    · have hnot : (m, ℓ) ∉ A ×ˢ C := fun h ↦ hm h.1
      rw [VectorMeasure.dirac_apply_of_notMem hnot, mul_zero,
        Set.indicator_of_notMem hm, zero_mul]
  rw [hsplit, ProbMultisetMeasure.vectorMeasure_finset_sum_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [smul_apply, smul_eq_mul]
  by_cases hmem : m + ℓ ∈ B
  · have hp : (m, ℓ) ∈ (fun p : (S → ℕ) × (S → ℕ) ↦ p.1 + p.2) ⁻¹' B := hmem
    rw [VectorMeasure.dirac_apply_of_mem (measurable_pi_add (discrete_measurableSet B)) hp,
      mul_one, Set.indicator_of_mem hmem]
  · have hp : (m, ℓ) ∉ (fun p : (S → ℕ) × (S → ℕ) ↦ p.1 + p.2) ⁻¹' B := hmem
    rw [VectorMeasure.dirac_apply_of_notMem hp, mul_zero, Set.indicator_of_notMem hmem]

/-- Convolution `&` on `𝒮(ℕ^S)`. -/
noncomputable def conv (μ ν : FiniteSupportSignedMeasure S) : FiniteSupportSignedMeasure S where
  toSignedMeasure := smConv μ.toSignedMeasure ν.toSignedMeasure
  finite_support := by
    classical
    refine ((μ.finite_support.toFinset ×ˢ ν.finite_support.toFinset).image
      (fun p ↦ p.1 + p.2)).finite_toSet.subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq] at hk
    rw [discrete_conv_apply] at hk
    by_contra hnot
    apply hk
    refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    have hnot_mem : m + ℓ ∉ ({k} : Set (S → ℕ)) := fun heq ↦
      hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(m, ℓ), Finset.mem_product.mpr ⟨hm, hℓ⟩, Set.mem_singleton_iff.mp heq⟩))
    exact Set.indicator_of_notMem hnot_mem _

/-- **Lemma `lem:RAlgS` (`main.tex:210-213`, ring structure)**:
`(𝒮(ℕ^S), +, -, 0, &, δ_{∅})` is a commutative unital associative ring. -/
noncomputable instance instCommRing : CommRing (FiniteSupportSignedMeasure S) where
  mul := conv
  one := dirac 0
  mul_assoc a b c := by
    apply FiniteSupportSignedMeasure.ext
    exact smConv_assoc a.toSignedMeasure b.toSignedMeasure c.toSignedMeasure
  one_mul a := by
    apply FiniteSupportSignedMeasure.ext
    exact smConv_dirac_zero_left a.toSignedMeasure
  mul_comm a b := by
    apply FiniteSupportSignedMeasure.ext
    exact smConv_comm a.toSignedMeasure b.toSignedMeasure
  mul_one a := by
    apply FiniteSupportSignedMeasure.ext
    exact smConv_dirac_zero_right a.toSignedMeasure
  left_distrib a b c := by
    apply FiniteSupportSignedMeasure.ext
    exact smConv_add_right a.toSignedMeasure b.toSignedMeasure c.toSignedMeasure
  right_distrib a b c := by
    apply FiniteSupportSignedMeasure.ext
    exact smConv_add_left a.toSignedMeasure b.toSignedMeasure c.toSignedMeasure
  zero_mul a := by
    apply FiniteSupportSignedMeasure.ext
    exact smConv_zero_left a.toSignedMeasure
  mul_zero a := by
    apply FiniteSupportSignedMeasure.ext
    exact smConv_zero_right a.toSignedMeasure

/-- **Lemma `lem:RAlgS` (`main.tex:210-213`, `ℝ`-algebra structure)**:
`FiniteSupportSignedMeasure S` is a commutative unital associative `ℝ`-algebra. -/
noncomputable instance instAlgebra : Algebra ℝ (FiniteSupportSignedMeasure S) :=
  Algebra.ofModule
    (fun r a b ↦ by
      apply FiniteSupportSignedMeasure.ext
      exact smConv_smul_left r a.toSignedMeasure b.toSignedMeasure)
    (fun r a b ↦ by
      apply FiniteSupportSignedMeasure.ext
      exact smConv_smul_right r a.toSignedMeasure b.toSignedMeasure)

/-- Convolution of Dirac measures on `S → ℕ`. -/
theorem dirac_mul_dirac (m ℓ : S → ℕ) : dirac m * dirac ℓ = dirac (m + ℓ) := by
  apply FiniteSupportSignedMeasure.ext
  exact smConv_dirac_dirac m ℓ

/-- `dirac 0 = 1`. -/
@[simp]
theorem dirac_zero : (dirac 0 : FiniteSupportSignedMeasure S) = 1 := rfl

/-- Product of powers of singleton Dirac measures equals the Dirac measure of the multiset. -/
theorem finset_prod_dirac_single [DecidableEq S] (d : S →₀ ℕ) :
    ∏ s ∈ d.support, (dirac (Pi.single s 1)) ^ (d s) = dirac (fun s ↦ d s) := by
  have hpow : ∀ (s : S) (n : ℕ), (dirac (Pi.single s 1)) ^ n = dirac (Pi.single s n) := by
    intro s n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, dirac_mul_dirac]
      congr 1; ext t; by_cases h : t = s <;> simp [h]
  simp_rw [hpow]
  have hprod : ∀ (F : Finset S),
      ∏ s ∈ F, dirac (Pi.single s (d s)) =
        dirac (fun t ↦ if t ∈ F then d t else 0) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
      exact dirac_zero.symm
    | insert a F ha ih =>
      rw [Finset.prod_insert ha, ih, dirac_mul_dirac]
      congr 1; ext t
      by_cases hta : t = a
      · subst hta; simp [ha]
      · simp [hta]
  rw [hprod]
  congr 1; ext t
  by_cases ht : t ∈ d.support
  · simp [ht]
  · simp [ht, Finsupp.notMem_support_iff.mp ht]

@[simp] theorem toSignedMeasure_zero :
    (0 : FiniteSupportSignedMeasure S).toSignedMeasure = 0 := rfl
@[simp] theorem toSignedMeasure_add (μ ν : FiniteSupportSignedMeasure S) :
    (μ + ν).toSignedMeasure = μ.toSignedMeasure + ν.toSignedMeasure := rfl

end

/-- The canonical `ℝ`-algebra homomorphism `φ_S : ℝ[S] → 𝒮(ℕ^S)` sending `s ↦ δ_{ {s} }`. -/
noncomputable def phiHom (S : Type*) [Fintype S] :
    MvPolynomial S ℝ →ₐ[ℝ] FiniteSupportSignedMeasure S :=
  MvPolynomial.aeval fun s ↦ by
    classical exact dirac (Pi.single s 1)

section
variable {S : Type*} [Fintype S]

/-- Action of `phiHom S` on a monomial `monomial d r`. -/
theorem phiHom_monomial (d : S →₀ ℕ) (r : ℝ) :
    phiHom S (MvPolynomial.monomial d r) = r • dirac (fun s ↦ d s) := by
  classical
  rw [phiHom, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
  congr 1
  simpa [Finsupp.prod] using finset_prod_dirac_single d

/-- Singleton mass of `phiHom S p` at `m : S → ℕ` equals the coefficient `p.coeff m`. -/
theorem phiHom_apply_singleton (p : MvPolynomial S ℝ) (m : S → ℕ) :
    (phiHom S p).toSignedMeasure {m} = p.coeff (Finsupp.equivFunOnFinite.symm m) := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  have hsum : (∑ d ∈ p.support, phiHom S (MvPolynomial.monomial d (p.coeff d))).toSignedMeasure {m}
      = ∑ d ∈ p.support, (phiHom S (MvPolynomial.monomial d (p.coeff d))).toSignedMeasure {m} := by
    induction p.support using Finset.induction_on with
    | empty => simp
    | insert a F ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, toSignedMeasure_add, add_apply, ih]
  rw [hsum]
  have hterm : ∀ d ∈ p.support,
      (phiHom S (MvPolynomial.monomial d (p.coeff d))).toSignedMeasure {m} =
        if d = Finsupp.equivFunOnFinite.symm m then p.coeff d else 0 := by
    intro d _
    rw [phiHom_monomial]
    change (p.coeff d • VectorMeasure.dirac (fun s ↦ d s) (1 : ℝ)) {m} = _
    rw [smul_apply, smul_eq_mul]
    by_cases hdm : d = Finsupp.equivFunOnFinite.symm m
    · have hfun : (fun s ↦ d s) = m := by
        subst hdm; funext s; simp
      rw [hfun, VectorMeasure.dirac_apply_of_mem (discrete_measurableSet _) rfl, mul_one]
      simp [hdm]
    · have hfun : (fun s ↦ d s) ≠ m := fun heq ↦ hdm (by
        ext s; exact congrFun heq s)
      rw [VectorMeasure.dirac_apply_of_notMem (by simpa [Set.mem_singleton_iff] using hfun),
        mul_zero]
      simp [hdm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hmem).symm

end

/-- **Lemma `lem:RAlgS` (`main.tex:210-213`, isomorphism `φ_S : ℝ[S] ≃ₐ[ℝ] 𝒮(ℕ^S)`)**. -/
noncomputable def phiEquiv (S : Type*) [Fintype S] :
    MvPolynomial S ℝ ≃ₐ[ℝ] FiniteSupportSignedMeasure S :=
  AlgEquiv.ofBijective (phiHom S)
    ⟨fun p q hpq ↦ by
      ext d
      have h1 := phiHom_apply_singleton p (fun s ↦ d s)
      have h2 := phiHom_apply_singleton q (fun s ↦ d s)
      rw [hpq] at h1
      have hd : Finsupp.equivFunOnFinite.symm (fun s ↦ d s) = d := by ext s; rfl
      rw [hd] at h1 h2
      exact h1.symm.trans h2,
    fun μ ↦ by
      classical
      let p : MvPolynomial S ℝ :=
        ∑ m ∈ μ.finite_support.toFinset,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) (μ.toSignedMeasure {m})
      refine ⟨p, ext_singleton fun m ↦ ?_⟩
      rw [phiHom_apply_singleton]
      simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      have hite : ∀ x ∈ μ.finite_support.toFinset,
          (if Finsupp.equivFunOnFinite.symm x = Finsupp.equivFunOnFinite.symm m
            then μ.toSignedMeasure {x} else 0) =
          if x = m then μ.toSignedMeasure {x} else 0 := fun x _ ↦ by
        simp [Finsupp.equivFunOnFinite.symm.injective.eq_iff]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · by_contra hne
        exact hm (μ.finite_support.mem_toFinset.mpr (Ne.symm hne))⟩

section
variable {S T : Type*} [Fintype S] [Fintype T]

/-- `phiEquiv S` maps `X s` to `δ_{ {s} }`. -/
@[simp]
theorem phiEquiv_X [DecidableEq S] (s : S) :
    phiEquiv S (MvPolynomial.X s) = dirac (Pi.single s 1) := by
  change phiHom S (MvPolynomial.X s) = dirac (Pi.single s 1)
  simp only [phiHom, MvPolynomial.aeval_X]
  congr 1; ext t; by_cases h : t = s <;> simp [h]

/-- Functorial multiset map `ℕ^f : ℕ^S → ℕ^T` induced by `f : S → T`. -/
noncomputable def multisetMap (f : S → T) (m : S → ℕ) : T → ℕ := by
  classical exact fun t ↦ ∑ s ∈ Finset.univ.filter (fun s ↦ f s = t), m s

omit [Fintype T] in
/-- `multisetMap f` is an additive monoid homomorphism. -/
theorem multisetMap_add (f : S → T) (m ℓ : S → ℕ) :
    multisetMap f (m + ℓ) = multisetMap f m + multisetMap f ℓ := by
  classical
  funext t
  simp [multisetMap, Finset.sum_add_distrib]

omit [Fintype T] in
/-- `multisetMap f` maps `0` to `0`. -/
@[simp]
theorem multisetMap_zero (f : S → T) : multisetMap f 0 = 0 := by
  classical
  funext t
  simp [multisetMap]

omit [Fintype T] in
/-- `multisetMap f` maps `Pi.single s 1` to `Pi.single (f s) 1`. -/
theorem multisetMap_single [DecidableEq S] [DecidableEq T] (f : S → T) (s : S) :
    multisetMap f (Pi.single s 1) = Pi.single (f s) 1 := by
  funext t
  unfold multisetMap
  by_cases h : t = f s
  · subst h
    rw [Pi.single_eq_same, Finset.sum_eq_single s]
    · simp
    · intro x _ hxs; simp [Pi.single_eq_of_ne hxs]
    · intro hs
      simp at hs
  · rw [Pi.single_eq_of_ne h]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hfx : f x = t := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx
    have hxs : x ≠ s := fun hxs ↦ h (hfx.symm.trans (congrArg f hxs))
    simp [Pi.single_eq_of_ne hxs]

/-- Pushforward `𝒮(ℕ^f) : 𝒮(ℕ^S) →ₐ[ℝ] 𝒮(ℕ^T)` induced by `f : S → T`. -/
noncomputable def mapFunc (f : S → T) :
    FiniteSupportSignedMeasure S →ₐ[ℝ] FiniteSupportSignedMeasure T where
  toFun μ :=
    { toSignedMeasure := μ.toSignedMeasure.map (multisetMap f)
      finite_support := by
        classical
        refine (μ.finite_support.toFinset.image (multisetMap f)).finite_toSet.subset fun y hy ↦ ?_
        simp only [Set.mem_ofPred_eq] at hy
        have hmeas : Measurable (multisetMap f) := fun _ _ ↦ discrete_measurableSet _
        rw [VectorMeasure.map_apply _ hmeas (discrete_measurableSet _), μ.apply_eq_sum] at hy
        by_contra hnot
        apply hy
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hnot_mem : m ∉ multisetMap f ⁻¹' ({y} : Set (T → ℕ)) := fun heq ↦
          hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, hm, Set.mem_singleton_iff.mp heq⟩))
        exact Set.indicator_of_notMem hnot_mem _ }
  map_one' := by
    apply FiniteSupportSignedMeasure.ext
    have hmeas : Measurable (multisetMap f) := fun _ _ ↦ discrete_measurableSet _
    change (VectorMeasure.dirac (0 : S → ℕ) 1).map (multisetMap f) = VectorMeasure.dirac 0 1
    rw [vectorMeasure_map_dirac _ _ hmeas, multisetMap_zero]
  map_mul' μ ν := by
    apply FiniteSupportSignedMeasure.ext
    have hmeas : Measurable (multisetMap f) := fun _ _ ↦ discrete_measurableSet _
    change (smConv μ.toSignedMeasure ν.toSignedMeasure).map (multisetMap f) =
      smConv (μ.toSignedMeasure.map (multisetMap f)) (ν.toSignedMeasure.map (multisetMap f))
    unfold smConv
    rw [smProd_map_left _ _ hmeas, smProd_map_right _ _ hmeas,
      vectorMeasure_map_comp _ (measurable_id.prodMap hmeas) (hmeas.prodMap measurable_id),
      vectorMeasure_map_comp _ ((hmeas.prodMap measurable_id).comp (measurable_id.prodMap hmeas))
        measurable_pi_add,
      vectorMeasure_map_comp _ measurable_pi_add hmeas]
    congr 1
    funext ⟨m, ℓ⟩
    exact multisetMap_add f m ℓ
  map_zero' := by
    apply FiniteSupportSignedMeasure.ext
    exact VectorMeasure.map_zero _
  map_add' μ ν := by
    apply FiniteSupportSignedMeasure.ext
    have hmeas : Measurable (multisetMap f) := fun _ _ ↦ discrete_measurableSet _
    exact vectorMeasure_map_add _ _ hmeas
  commutes' r := by
    apply FiniteSupportSignedMeasure.ext
    have hmeas : Measurable (multisetMap f) := fun _ _ ↦ discrete_measurableSet _
    change ((algebraMap ℝ (FiniteSupportSignedMeasure S) r).toSignedMeasure).map (multisetMap f) =
      (algebraMap ℝ (FiniteSupportSignedMeasure T) r).toSignedMeasure
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change (r • VectorMeasure.dirac (0 : S → ℕ) 1).map (multisetMap f) =
      r • VectorMeasure.dirac (0 : T → ℕ) 1
    rw [vectorMeasure_map_smul _ _ hmeas, vectorMeasure_map_dirac _ _ hmeas, multisetMap_zero]

/-- **Lemma `lem:RAlgS` (`main.tex:235-251`, naturality)**:
For any function `f : S → T`, `𝒮(ℕ^f) ∘ φ_S = φ_T ∘ ℝ[f]`. -/
theorem phiEquiv_naturality (f : S → T) :
    (mapFunc f).comp (phiEquiv S).toAlgHom =
      (phiEquiv T).toAlgHom.comp (MvPolynomial.rename f) := by
  classical
  apply MvPolynomial.algHom_ext
  intro s
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.rename_X,
    phiEquiv_X]
  apply FiniteSupportSignedMeasure.ext
  have hmeas : Measurable (multisetMap f) := fun _ _ ↦ discrete_measurableSet _
  change (VectorMeasure.dirac (Pi.single s 1) 1).map (multisetMap f) =
    VectorMeasure.dirac (Pi.single (f s) 1) 1
  rw [vectorMeasure_map_dirac _ _ hmeas, multisetMap_single]

end

end FiniteSupportSignedMeasure

end Papers.arxiv_2507_10980
