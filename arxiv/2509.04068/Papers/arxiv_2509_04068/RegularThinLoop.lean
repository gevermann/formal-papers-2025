module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Muzychuk, Christian Pech, Andrew
   Woldar, "Classification of thin Jordan schemes", arXiv:2509.04068,
   https://arxiv.org/abs/2509.04068, DOI: https://doi.org/10.5802/alco.489. Original paper
   copyright (c) 2026 Mikhail Muzychuk, Christian Pech, Andrew Woldar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.Loop.HalfHom
public import PaperLib.Algebra.Loop.MoufangAssociativity
public import PaperLib.Algebra.Loop.RingAlternative
public import PaperLib.Combinatorics.AssociationScheme.JordanAut
public import PaperLib.Combinatorics.AssociationScheme.JordanBipartition
public import PaperLib.Combinatorics.AssociationScheme.JordanConfig
public import PaperLib.Combinatorics.AssociationScheme.Rainbow
public import PaperLib.Combinatorics.AssociationScheme.RainbowFusion
public import PaperLib.Combinatorics.AssociationScheme.RelCoherentConfig
public import PaperLib.Combinatorics.AssociationScheme.ThinCoherentConfig

import Mathlib.Data.Fintype.BigOperators

/-!
# Section 3.2.1: Regular Thin Jordan Schemes and Moufang Loops

Formalizes the first half of Section 3.2 of Muzychuk–Pech–Woldar (*Classification of thin Jordan
schemes*, arXiv:2509.04068):

* Pointed loop structure `pointedLoop hJ hreg ω₀` on the basic relations $S$ of a finite regular
  thin Jordan scheme $(\Omega, S)$ with base point $\omega_0 \in \Omega$, together with
  Proposition (L507) establishing unit, left inverse property, and right division.
* Proposition (L535) (`conj`): bijection $\sigma(s) = s(\omega_0)$, permutation conjugation
  $\sigma^{-1} a \sigma = \ell_a$, and the Latin-square isotopism $(\sigma, \sigma, \mathrm{id})$
  between $(v / u)$ and $(S(\alpha, \beta))$.
* Propositions (L568) (`commute`), (L582) (`part`), Corollary (L629), (L631) (`inverse`),
  (L638) (alternativity), and (L652) (`moufang`), proving $(S, \diamond)$ is a Moufang loop.
* Proposition (L682): every thin symmetric Jordan scheme gives an elementary abelian $2$-group
  and is a symmetric association scheme.
-/

public section

open scoped Matrix
open AssociationScheme

namespace Papers.arxiv_2509_04068

/-! ### Left-Multiplication Relation Rainbow and Latin-Square Isotopisms -/

section SharedDefs

/-- The binary relation $\hat{a} = \{(x, a \cdot x) \mid x \in L\}$ (graph of $\ell_a$) for an
element $a$ of a loop (or quasigroup) $L$. -/
def hatRel {L : Type*} [Mul L] (a : L) : Set (L × L) :=
  {p : L × L | a * p.1 = p.2}

@[simp] lemma mem_hatRel_iff {L : Type*} [Mul L] {a x y : L} :
    (x, y) ∈ hatRel a ↔ a * x = y := Iff.rfl

/-- The set of left-multiplication graphs $\{\ell_a \mid a \in L\}$ on a loop $L$. -/
def hatRelSet (L : Type*) [Mul L] : Set (Set (L × L)) :=
  Set.range (hatRel (L := L))

lemma mem_hatRelSet_iff {L : Type*} [Mul L] {s : Set (L × L)} :
    s ∈ hatRelSet L ↔ ∃ a : L, hatRel a = s := Iff.rfl

/-- `hatRel` is injective on any `MulOneClass` (in particular on any loop). -/
lemma hatRel_injective {L : Type*} [MulOneClass L] : Function.Injective (hatRel (L := L)) := by
  intro a b h
  have ha : (1, a) ∈ hatRel a := mem_hatRel_iff.mpr (mul_one a)
  rw [h] at ha
  exact (mem_hatRel_iff.mp ha).symm.trans (mul_one b)

/-- Predicate asserting that `(α, β, γ)` is a Latin-square isotopism between `L` and `L'`
(L532–534): `γ (L x₁ x₂) = L' (α x₁) (β x₂)` for all `x₁, x₂`. -/
def IsLatinSquareIsotopism {X Y S S' : Type*} (L : X → X → S) (L' : Y → Y → S')
    (α β : X ≃ Y) (γ : S ≃ S') : Prop :=
  ∀ x₁ x₂ : X, γ (L x₁ x₂) = L' (α x₁) (β x₂)

end SharedDefs

/-! ### Pointed Permutation Extraction and Loop Structure (Propositions L507 and L535) -/

section PointedLoop

variable {Ω : Type*} [Finite Ω] {S : Set (Set (Ω × Ω))}

/-- The unique permutation `Equiv.Perm Ω` whose graph is a given basic relation `s ∈ S` of a
regular thin Jordan scheme. -/
noncomputable def pointedRelPerm (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S)
    (s : S) : Equiv.Perm Ω :=
  (IsThinRel.existsUnique_perm_of_isRegularRel (hreg s.1 s.2) (hJ.2 s.1 s.2)
    ((IsRelJordanConfig.isRelRainbow hJ.1.1).nonempty s.2)).choose

lemma pointedRelPerm_spec (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S) (s : S) :
    s.1 = {p : Ω × Ω | pointedRelPerm hJ hreg s p.1 = p.2} :=
  (IsThinRel.existsUnique_perm_of_isRegularRel (hreg s.1 s.2) (hJ.2 s.1 s.2)
    ((IsRelJordanConfig.isRelRainbow hJ.1.1).nonempty s.2)).choose_spec.1

lemma mem_iff_pointedRelPerm (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S)
    (s : S) {x y : Ω} : (x, y) ∈ s.1 ↔ pointedRelPerm hJ hreg s x = y := by
  have hs := pointedRelPerm_spec hJ hreg s
  conv_lhs => rw [hs]
  rfl

lemma pointedRelPerm_injective (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S) :
    Function.Injective (pointedRelPerm hJ hreg) := by
  intro s₁ s₂ h
  apply Subtype.ext
  rw [pointedRelPerm_spec hJ hreg s₁, pointedRelPerm_spec hJ hreg s₂, h]

lemma pointedRelPerm_eq_of_apply_eq (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S)
    {s₁ s₂ : S} {x : Ω} (h : pointedRelPerm hJ hreg s₁ x = pointedRelPerm hJ hreg s₂ x) :
    s₁ = s₂ := by
  have hm₁ : (x, pointedRelPerm hJ hreg s₁ x) ∈ s₁.1 :=
    (mem_iff_pointedRelPerm hJ hreg s₁).mpr rfl
  have hm₂ : (x, pointedRelPerm hJ hreg s₁ x) ∈ s₂.1 :=
    (mem_iff_pointedRelPerm hJ hreg s₂).mpr h.symm
  exact Subtype.ext ((IsRelJordanConfig.isRelRainbow hJ.1.1).eq_of_mem s₁.2 s₂.2 hm₁ hm₂)

lemma pointedRelPerm_diag (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S) :
    pointedRelPerm hJ hreg
      ⟨fullDiagRel Ω, isHomogeneousRelRainbow_iff.mp hJ.1.2⟩ = 1 := by
  ext x
  exact (mem_iff_pointedRelPerm hJ hreg _).mp (mem_fullDiagRel_iff.mpr rfl)

lemma pointedRelPerm_relTranspose (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S)
    (s : S) :
    pointedRelPerm hJ hreg (relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1) s) =
      (pointedRelPerm hJ hreg s)⁻¹ := by
  ext x
  have hm : (x, (pointedRelPerm hJ hreg s)⁻¹ x) ∈
      (relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1) s).1 := by
    rw [relTransposePerm_apply, mem_relTranspose_iff, mem_iff_pointedRelPerm hJ hreg s]
    change (pointedRelPerm hJ hreg s * (pointedRelPerm hJ hreg s)⁻¹) x = x
    rw [mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
  exact (mem_iff_pointedRelPerm hJ hreg _).mp hm

lemma pointedRelPerm_relAt (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S)
    (x y : Ω) :
    pointedRelPerm hJ hreg
      ⟨relAt S x y, (IsRelJordanConfig.isRelRainbow hJ.1.1).relAt_mem x y⟩ x = y :=
  (mem_iff_pointedRelPerm hJ hreg _).mp
    ((IsRelJordanConfig.isRelRainbow hJ.1.1).mem_relAt x y)

/-- The pointed binary operation $a \diamond b = S(\omega_0, a(b(\omega_0)))$ on $S$ (L502). -/
@[instance_reducible]
noncomputable def pointedLoop (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S)
    (ω₀ : Ω) : Loop S where
  mul a b := ⟨relAt S ω₀ (pointedRelPerm hJ hreg a (pointedRelPerm hJ hreg b ω₀)),
    (IsRelJordanConfig.isRelRainbow hJ.1.1).relAt_mem _ _⟩
  one := ⟨fullDiagRel Ω, isHomogeneousRelRainbow_iff.mp hJ.1.2⟩
  ldiv a b := ⟨relAt S ω₀ ((pointedRelPerm hJ hreg a)⁻¹ (pointedRelPerm hJ hreg b ω₀)),
    (IsRelJordanConfig.isRelRainbow hJ.1.1).relAt_mem _ _⟩
  rdiv b a := ⟨relAt S (pointedRelPerm hJ hreg a ω₀) (pointedRelPerm hJ hreg b ω₀),
    (IsRelJordanConfig.isRelRainbow hJ.1.1).relAt_mem _ _⟩
  mul_ldiv_cancel a b := by
    refine pointedRelPerm_eq_of_apply_eq hJ hreg (x := ω₀) ?_
    change pointedRelPerm hJ hreg ⟨relAt S ω₀ _, _⟩ ω₀ = pointedRelPerm hJ hreg b ω₀
    rw [pointedRelPerm_relAt]
    rw [pointedRelPerm_relAt]
    change (pointedRelPerm hJ hreg a * (pointedRelPerm hJ hreg a)⁻¹) _ = _
    rw [mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
  ldiv_mul_cancel a b := by
    refine pointedRelPerm_eq_of_apply_eq hJ hreg (x := ω₀) ?_
    rw [pointedRelPerm_relAt]
    change (pointedRelPerm hJ hreg a)⁻¹
      (pointedRelPerm hJ hreg ⟨relAt S ω₀ _, _⟩ ω₀) = pointedRelPerm hJ hreg b ω₀
    rw [pointedRelPerm_relAt]
    change ((pointedRelPerm hJ hreg a)⁻¹ * pointedRelPerm hJ hreg a) _ = _
    rw [inv_mul_cancel, Equiv.Perm.coe_one, id_eq]
  rdiv_mul_cancel x y := by
    refine pointedRelPerm_eq_of_apply_eq hJ hreg (x := ω₀) ?_
    change pointedRelPerm hJ hreg ⟨relAt S ω₀ _, _⟩ ω₀ = pointedRelPerm hJ hreg x ω₀
    rw [pointedRelPerm_relAt, pointedRelPerm_relAt]
  mul_rdiv_cancel x y := by
    refine pointedRelPerm_eq_of_apply_eq hJ hreg (x := pointedRelPerm hJ hreg y ω₀) ?_
    change pointedRelPerm hJ hreg
      ⟨relAt S (pointedRelPerm hJ hreg y ω₀) (pointedRelPerm hJ hreg ⟨relAt S ω₀ _, _⟩ ω₀), _⟩
      (pointedRelPerm hJ hreg y ω₀) = pointedRelPerm hJ hreg x (pointedRelPerm hJ hreg y ω₀)
    rw [pointedRelPerm_relAt, pointedRelPerm_relAt]
  one_mul a := by
    refine pointedRelPerm_eq_of_apply_eq hJ hreg (x := ω₀) ?_
    change pointedRelPerm hJ hreg
      ⟨relAt S ω₀ (pointedRelPerm hJ hreg ⟨fullDiagRel Ω, _⟩ (pointedRelPerm hJ hreg a ω₀)), _⟩
      ω₀ = pointedRelPerm hJ hreg a ω₀
    rw [pointedRelPerm_relAt, pointedRelPerm_diag]
    rfl
  mul_one a := by
    refine pointedRelPerm_eq_of_apply_eq hJ hreg (x := ω₀) ?_
    change pointedRelPerm hJ hreg
      ⟨relAt S ω₀ (pointedRelPerm hJ hreg a (pointedRelPerm hJ hreg ⟨fullDiagRel Ω, _⟩ ω₀)), _⟩
      ω₀ = pointedRelPerm hJ hreg a ω₀
    rw [pointedRelPerm_relAt, pointedRelPerm_diag]
    rfl

lemma pointedLoop_mul_apply (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S)
    (ω₀ : Ω) (a b : S) :
    let _ := pointedLoop hJ hreg ω₀
    pointedRelPerm hJ hreg (a * b) ω₀ = pointedRelPerm hJ hreg a (pointedRelPerm hJ hreg b ω₀) :=
  pointedRelPerm_relAt hJ hreg _ _

lemma pointedLoop_mul_eq_iff (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S)
    (ω₀ : Ω) {a b c : S} :
    let _ := pointedLoop hJ hreg ω₀
    a * b = c ↔
      pointedRelPerm hJ hreg a (pointedRelPerm hJ hreg b ω₀) = pointedRelPerm hJ hreg c ω₀ := by
  dsimp only
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    exact (pointedLoop_mul_apply hJ hreg ω₀ a b).symm
  · refine pointedRelPerm_eq_of_apply_eq hJ hreg (x := ω₀) ?_
    rw [← pointedLoop_mul_apply hJ hreg ω₀ a b] at h
    exact h

private lemma pointedLoop_mul_relTranspose (hJ : IsThinRelJordanScheme S)
    (hreg : IsRegularRelRainbow S) (ω₀ : Ω) (a y : S) :
    let _ := pointedLoop hJ hreg ω₀
    a * (relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1) a * y) = y := by
  dsimp only
  let _ := pointedLoop hJ hreg ω₀
  refine (pointedLoop_mul_eq_iff hJ hreg ω₀).mpr ?_
  rw [pointedLoop_mul_apply, pointedRelPerm_relTranspose]
  change (pointedRelPerm hJ hreg a * (pointedRelPerm hJ hreg a)⁻¹) _ = _
  rw [mul_inv_cancel, Equiv.Perm.coe_one, id_eq]

private lemma pointedLoop_relTranspose_mul (hJ : IsThinRelJordanScheme S)
    (hreg : IsRegularRelRainbow S) (ω₀ : Ω) (a y : S) :
    let _ := pointedLoop hJ hreg ω₀
    relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1) a * (a * y) = y := by
  dsimp only
  let _ := pointedLoop hJ hreg ω₀
  refine (pointedLoop_mul_eq_iff hJ hreg ω₀).mpr ?_
  rw [pointedRelPerm_relTranspose, pointedLoop_mul_apply]
  change ((pointedRelPerm hJ hreg a)⁻¹ * pointedRelPerm hJ hreg a) _ = _
  rw [inv_mul_cancel, Equiv.Perm.coe_one, id_eq]

/-- **Proposition (L507)**: Properties of the pointed loop $(S, \diamond)$:
(a) $1_\Omega$ is neutral, (b) $a^t \diamond a = 1_\Omega$, (c) $a^t \diamond (a \diamond b) = b$,
and (d) $x \diamond a = b$ has a unique solution. -/
theorem prop_L507 (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S) (ω₀ : Ω) :
    let _ := pointedLoop hJ hreg ω₀
    (∀ a : S, (1 : S) * a = a ∧ a * (1 : S) = a) ∧
      (∀ a : S, relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1) a * a = 1) ∧
      (∀ a b : S, relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1) a * (a * b) = b) ∧
      (∀ a b : S, ∃! x : S, x * a = b) := by
  dsimp only
  let _ := pointedLoop hJ hreg ω₀
  have hLIP := pointedLoop_relTranspose_mul hJ hreg ω₀
  refine ⟨fun a ↦ ⟨one_mul a, mul_one a⟩, fun a ↦ ?_, hLIP, fun a b ↦ ?_⟩
  · simpa only [mul_one] using hLIP a 1
  · exact ⟨Quasigroup.rdiv b a, Quasigroup.rdiv_mul_cancel b a, fun x hx ↦
      mul_right_cancel (hx.trans (Quasigroup.rdiv_mul_cancel b a).symm)⟩

/-- In `pointedLoop hJ hreg ω₀`, the left inverse `Loop.leftInv a` equals `relTranspose a`. -/
lemma pointedLoop_leftInv_eq_relTranspose (hJ : IsThinRelJordanScheme S)
    (hreg : IsRegularRelRainbow S) (ω₀ : Ω) (a : S) :
    let _ := pointedLoop hJ hreg ω₀
    Loop.leftInv a = relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1) a := by
  dsimp only
  let _ := pointedLoop hJ hreg ω₀
  rw [Loop.leftInv_eq_iff]
  exact (prop_L507 hJ hreg ω₀).2.1 a

/-- The canonical bijection $\sigma : S \to \Omega$ given by $\sigma(s) = s(\omega_0)$
(Proposition L535(a)). -/
noncomputable def pointedSigma (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S)
    (ω₀ : Ω) : S ≃ Ω where
  toFun s := pointedRelPerm hJ hreg s ω₀
  invFun ω := ⟨relAt S ω₀ ω, (IsRelJordanConfig.isRelRainbow hJ.1.1).relAt_mem ω₀ ω⟩
  left_inv s := pointedRelPerm_eq_of_apply_eq hJ hreg (x := ω₀)
    (pointedRelPerm_relAt hJ hreg ω₀ (pointedRelPerm hJ hreg s ω₀))
  right_inv ω := pointedRelPerm_relAt hJ hreg ω₀ ω

/-- **Proposition (L535)**:
(a) $\sigma$ is a bijection `S ≃ Ω`,
(b) $\sigma^{-1} a \sigma = \ell_a$ for every $a \in S$, and
(c) $(\sigma, \sigma, \mathrm{id})$ is a Latin-square isotopism from $(v / u)$ to
$(S(\alpha, \beta))$. -/
theorem prop_L535 (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S) (ω₀ : Ω) :
    let _ := pointedLoop hJ hreg ω₀
    let σ := pointedSigma hJ hreg ω₀
    (Function.Bijective σ) ∧
      (∀ a s : S, σ.symm (pointedRelPerm hJ hreg a (σ s)) = Quasigroup.leftMulPerm a s) ∧
      IsLatinSquareIsotopism
        (fun u v : S ↦ Quasigroup.rdiv v u)
        (fun α β : Ω ↦
          (⟨relAt S α β, (IsRelJordanConfig.isRelRainbow hJ.1.1).relAt_mem α β⟩ : S))
        σ σ (Equiv.refl S) := by
  dsimp only
  let _ := pointedLoop hJ hreg ω₀
  let σ := pointedSigma hJ hreg ω₀
  refine ⟨σ.bijective, fun a s ↦ ?_, fun u v ↦ ?_⟩
  · rw [Quasigroup.leftMulPerm_apply]
    apply σ.injective
    rw [σ.apply_symm_apply]
    exact (pointedLoop_mul_apply hJ hreg ω₀ a s).symm
  · dsimp only [Equiv.refl_apply]
    refine pointedRelPerm_eq_of_apply_eq hJ hreg (x := σ u) ?_
    have h1 : pointedRelPerm hJ hreg (Quasigroup.rdiv v u) (σ u) = σ v := by
      have hmul : Quasigroup.rdiv v u * u = v := Quasigroup.rdiv_mul_cancel v u
      exact (pointedLoop_mul_eq_iff hJ hreg ω₀).mp hmul
    exact h1.trans (pointedRelPerm_relAt hJ hreg (σ u) (σ v)).symm

end PointedLoop

/-! ### Moufang Loop Proofs: Propositions (L568), (L582), (L631), (L638), (L652), and (L682) -/

section MoufangProof

variable {Ω : Type*} [Finite Ω] {S : Set (Set (Ω × Ω))}

/-- Combinatorial isomorphism between `hatRelSet S` and `S` induced by `pointedSigma`. -/
noncomputable def hatRelSetIsoPointed (hJ : IsThinRelJordanScheme S)
    (hreg : IsRegularRelRainbow S) (ω₀ : Ω) :
    let _ := pointedLoop hJ hreg ω₀
    RelRainbowIso (hatRelSet S) S := by
  let _ := pointedLoop hJ hreg ω₀
  let σ := pointedSigma hJ hreg ω₀
  refine ⟨σ, ?_⟩
  ext s
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    have himg : Prod.map σ σ '' hatRel a = a.1 := by
      ext ⟨α, β⟩
      simp only [Set.mem_image, mem_iff_pointedRelPerm hJ hreg a]
      refine ⟨?_, fun hab ↦ ?_⟩
      · rintro ⟨⟨x, y⟩, hxy, heq⟩
        have hxy' : a * x = y := mem_hatRel_iff.mp hxy
        have hx : σ x = α := congrArg Prod.fst heq
        have hy : σ y = β := congrArg Prod.snd heq
        have hb := (prop_L535 hJ hreg ω₀).2.1 a x
        rw [Quasigroup.leftMulPerm_apply, hxy'] at hb
        have hσ := congrArg σ hb
        rw [σ.apply_symm_apply, hx, hy] at hσ
        exact hσ
      · refine ⟨(σ.symm α, σ.symm β), ?_, Prod.ext (σ.apply_symm_apply α) (σ.apply_symm_apply β)⟩
        have hb := (prop_L535 hJ hreg ω₀).2.1 a (σ.symm α)
        rw [Quasigroup.leftMulPerm_apply, σ.apply_symm_apply, hab] at hb
        exact mem_hatRel_iff.mpr hb.symm
    change Prod.map ⇑σ ⇑σ '' hatRel a ∈ S
    rw [himg]
    exact a.2
  · intro hs
    refine ⟨hatRel (⟨s, hs⟩ : S), ⟨⟨s, hs⟩, rfl⟩, ?_⟩
    ext ⟨α, β⟩
    simp only [Set.mem_image]
    refine ⟨?_, fun hab ↦ ?_⟩
    · rintro ⟨⟨x, y⟩, hxy, heq⟩
      have hxy' : (⟨s, hs⟩ : S) * x = y := mem_hatRel_iff.mp hxy
      have hx : σ x = α := congrArg Prod.fst heq
      have hy : σ y = β := congrArg Prod.snd heq
      have hb := (prop_L535 hJ hreg ω₀).2.1 ⟨s, hs⟩ x
      rw [Quasigroup.leftMulPerm_apply, hxy'] at hb
      have hσ := congrArg σ hb
      rw [σ.apply_symm_apply, hx, hy] at hσ
      exact (mem_iff_pointedRelPerm hJ hreg ⟨s, hs⟩).mpr hσ
    · refine ⟨(σ.symm α, σ.symm β), ?_, Prod.ext (σ.apply_symm_apply α) (σ.apply_symm_apply β)⟩
      have hb := (prop_L535 hJ hreg ω₀).2.1 ⟨s, hs⟩ (σ.symm α)
      rw [Quasigroup.leftMulPerm_apply, σ.apply_symm_apply,
        (mem_iff_pointedRelPerm hJ hreg ⟨s, hs⟩).mp hab] at hb
      exact mem_hatRel_iff.mpr hb.symm

lemma isThinRelJordanScheme_hatRelSet_pointed (hJ : IsThinRelJordanScheme S)
    (hreg : IsRegularRelRainbow S) (ω₀ : Ω) :
    let _ := pointedLoop hJ hreg ω₀
    IsThinRelJordanScheme (hatRelSet S) := by
  let _ := pointedLoop hJ hreg ω₀
  exact (hatRelSetIsoPointed hJ hreg ω₀).isThinRelJordanScheme_iff.mpr hJ

/-- Equation (3) (L554): Jordan product of left-multiplication adjacency matrices. -/
theorem eq_jordan_mul_hatRel (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S)
    (ω₀ : Ω) (u v : S) :
    let _ := pointedLoop hJ hreg ω₀
    let _ : Fintype S := (IsRelJordanConfig.isRelRainbow hJ.1.1).finite.fintype
    relAdjMatrix ℂ (hatRel u) * relAdjMatrix ℂ (hatRel v) +
        relAdjMatrix ℂ (hatRel v) * relAdjMatrix ℂ (hatRel u) =
      relAdjMatrix ℂ (hatRel (u * v)) + relAdjMatrix ℂ (hatRel (v * u)) := by
  dsimp only
  classical
  cases nonempty_fintype Ω
  let _ := pointedLoop hJ hreg ω₀
  let _ : Fintype S := (IsRelJordanConfig.isRelRainbow hJ.1.1).finite.fintype
  have hJL := isThinRelJordanScheme_hatRelSet_pointed hJ hreg ω₀
  have hS_L : IsRelJordanConfig (hatRelSet S) := hJL.1.1
  let _ : Fintype (hatRelSet S) := (IsRelJordanConfig.isRelRainbow hS_L).finite.fintype
  have h2 := two_smul_jordanMul_relAdjMatrix ℂ hS_L ⟨u, rfl⟩ ⟨v, rfl⟩
  rw [two_smul_jordanMul] at h2
  have hrow1 : ∀ c : S,
      jordanIntersectionNumber (hatRel u) (hatRel v) (hatRel c) =
        (if c = u * v then 1 else 0) + (if c = v * u then 1 else 0) := by
    intro c
    have hev := congr_fun (congr_fun h2 1) c
    have hmul_entry : ∀ a b : S, (relAdjMatrix ℂ (hatRel a) * relAdjMatrix ℂ (hatRel b)) 1 c =
        if b * a = c then (1 : ℂ) else 0 := by
      intro a b
      rw [Matrix.mul_apply]
      have hsum : ∑ y : S, relAdjMatrix ℂ (hatRel a) 1 y * relAdjMatrix ℂ (hatRel b) y c =
          relAdjMatrix ℂ (hatRel a) 1 a * relAdjMatrix ℂ (hatRel b) a c := by
        refine Finset.sum_eq_single a (fun y _ hya ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
        rw [relAdjMatrix_apply_of_notMem fun hm ↦
          hya ((mul_one a).symm.trans (mem_hatRel_iff.mp hm)).symm, zero_mul]
      rw [hsum, relAdjMatrix_apply_of_mem (mem_hatRel_iff.mpr (mul_one a)), one_mul]
      by_cases hba : b * a = c
      · simp [hba, relAdjMatrix_apply_of_mem]
      · simp [hba, relAdjMatrix_apply_of_notMem]
    rw [Matrix.add_apply, hmul_entry u v, hmul_entry v u] at hev
    have hc_mem : hatRel c ∈ hatRelSet S := ⟨c, rfl⟩
    have hrhs : (∑ t : hatRelSet S,
        (jordanIntersectionNumber (hatRel u) (hatRel v) t.1 : ℂ) • relAdjMatrix ℂ t.1) 1 c =
        (jordanIntersectionNumber (hatRel u) (hatRel v) (hatRel c) : ℂ) := by
      rw [Matrix.sum_apply, Finset.sum_eq_single ⟨hatRel c, hc_mem⟩]
      · rw [Matrix.smul_apply, smul_eq_mul,
          relAdjMatrix_apply_of_mem (mem_hatRel_iff.mpr (mul_one c)), mul_one]
      · rintro ⟨t, ⟨d, rfl⟩⟩ _ hne
        rw [Matrix.smul_apply, smul_eq_mul, relAdjMatrix_apply_of_notMem fun hm ↦
          hne (Subtype.ext (congrArg hatRel ((mul_one d).symm.trans (mem_hatRel_iff.mp hm)))),
          mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hrhs] at hev
    have hev_nat : ((if v * u = c then 1 else 0) + (if u * v = c then 1 else 0) : ℕ) =
        jordanIntersectionNumber (hatRel u) (hatRel v) (hatRel c) := by
      apply Nat.cast_injective (R := ℂ)
      push_cast
      simpa [eq_comm] using hev
    rw [← hev_nat, add_comm]
    simp [eq_comm]
  rw [h2]
  have hbij : ∑ t : hatRelSet S,
      (jordanIntersectionNumber (hatRel u) (hatRel v) t.1 : ℂ) • relAdjMatrix ℂ t.1 =
      ∑ c : S, ((if c = u * v then (1 : ℂ) else 0) + (if c = v * u then 1 else 0)) •
        relAdjMatrix ℂ (hatRel c) := by
    let e : S ≃ hatRelSet S := Equiv.ofBijective (fun c ↦ ⟨hatRel c, ⟨c, rfl⟩⟩)
      ⟨fun _ _ h ↦ hatRel_injective (congrArg Subtype.val h),
       fun ⟨_, c, rfl⟩ ↦ ⟨c, rfl⟩⟩
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change ((jordanIntersectionNumber (hatRel u) (hatRel v) (hatRel c) : ℂ)) •
        relAdjMatrix ℂ (hatRel c) = _
    rw [hrow1 c]
    push_cast
    rfl
  rw [hbij]
  simp_rw [add_smul, Finset.sum_add_distrib]
  congr 1 <;> simp [Finset.sum_ite_eq']

/-- Equation (4) (L558): the weak-associativity identity
$\{u \diamond (v \diamond w), v \diamond (u \diamond w)\} =
\{(u \diamond v) \diamond w, (v \diamond u) \diamond w\}$. -/
theorem eq_jordan_mul_and_c_assoc (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S)
    (ω₀ : Ω) (u v w : S) :
    let _ := pointedLoop hJ hreg ω₀
    (u * (v * w) = (u * v) * w ∧ v * (u * w) = (v * u) * w) ∨
      (u * (v * w) = (v * u) * w ∧ v * (u * w) = (u * v) * w) := by
  classical
  cases nonempty_fintype Ω
  let _ := pointedLoop hJ hreg ω₀
  let _ : Fintype S := (IsRelJordanConfig.isRelRainbow hJ.1.1).finite.fintype
  have hmat := eq_jordan_mul_hatRel hJ hreg ω₀ u v
  have hrow_w := fun z : S ↦ congr_fun (congr_fun hmat w) z
  have hprod_apply : ∀ a b z : S, (relAdjMatrix ℂ (hatRel a) * relAdjMatrix ℂ (hatRel b)) w z =
      if b * (a * w) = z then (1 : ℂ) else 0 := by
    intro a b z
    rw [Matrix.mul_apply]
    have hsum : ∑ y : S, relAdjMatrix ℂ (hatRel a) w y * relAdjMatrix ℂ (hatRel b) y z =
        relAdjMatrix ℂ (hatRel a) w (a * w) * relAdjMatrix ℂ (hatRel b) (a * w) z := by
      refine Finset.sum_eq_single (a * w) (fun y _ hy ↦ ?_)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))
      rw [relAdjMatrix_apply_of_notMem fun hm ↦ hy (mem_hatRel_iff.mp hm).symm, zero_mul]
    rw [hsum, relAdjMatrix_apply_of_mem (mem_hatRel_iff.mpr rfl), one_mul]
    by_cases hbz : b * (a * w) = z
    · simp [hbz, relAdjMatrix_apply_of_mem]
    · simp [hbz, relAdjMatrix_apply_of_notMem]
  have he1 := hrow_w (u * (v * w))
  simp only [Matrix.add_apply, hprod_apply, ↓reduceIte] at he1
  have hlhs_pos : (if v * (u * w) = u * (v * w) then (1 : ℂ) else 0) + 1 ≠ 0 := by
    split_ifs <;> norm_num
  have hrhs1 : u * (v * w) = (u * v) * w ∨ u * (v * w) = (v * u) * w := by
    by_contra hneither
    push Not at hneither
    have h0 : relAdjMatrix ℂ (hatRel (u * v)) w (u * (v * w)) +
        relAdjMatrix ℂ (hatRel (v * u)) w (u * (v * w)) = 0 := by
      rw [relAdjMatrix_apply_of_notMem fun hm ↦ hneither.1 (mem_hatRel_iff.mp hm).symm,
        relAdjMatrix_apply_of_notMem fun hm ↦ hneither.2 (mem_hatRel_iff.mp hm).symm, add_zero]
    exact hlhs_pos (he1.trans h0)
  have he2 := hrow_w (v * (u * w))
  simp only [Matrix.add_apply, hprod_apply, ↓reduceIte] at he2
  have hlhs2_pos : (1 : ℂ) + (if u * (v * w) = v * (u * w) then 1 else 0) ≠ 0 := by
    split_ifs <;> norm_num
  have hrhs2 : v * (u * w) = (u * v) * w ∨ v * (u * w) = (v * u) * w := by
    by_contra hneither
    push Not at hneither
    have h0 : relAdjMatrix ℂ (hatRel (u * v)) w (v * (u * w)) +
        relAdjMatrix ℂ (hatRel (v * u)) w (v * (u * w)) = 0 := by
      rw [relAdjMatrix_apply_of_notMem fun hm ↦ hneither.1 (mem_hatRel_iff.mp hm).symm,
        relAdjMatrix_apply_of_notMem fun hm ↦ hneither.2 (mem_hatRel_iff.mp hm).symm, add_zero]
    exact hlhs2_pos (he2.trans h0)
  have he3 := hrow_w ((u * v) * w)
  simp only [Matrix.add_apply, hprod_apply] at he3
  have hrhs3 : u * (v * w) = (u * v) * w ∨ v * (u * w) = (u * v) * w := by
    by_contra hneither
    push Not at hneither
    have h0 : (if v * (u * w) = (u * v) * w then (1 : ℂ) else 0) +
        (if u * (v * w) = (u * v) * w then 1 else 0) = 0 := by
      simp [hneither.2, hneither.1]
    have hpos : relAdjMatrix ℂ (hatRel (u * v)) w ((u * v) * w) +
        relAdjMatrix ℂ (hatRel (v * u)) w ((u * v) * w) ≠ 0 := by
      rw [relAdjMatrix_apply_of_mem (mem_hatRel_iff.mpr rfl)]
      by_cases hmem : (w, (u * v) * w) ∈ hatRel (v * u)
      · rw [relAdjMatrix_apply_of_mem hmem]; norm_num
      · rw [relAdjMatrix_apply_of_notMem hmem]; norm_num
    exact hpos (he3.symm.trans h0)
  have he4 := hrow_w ((v * u) * w)
  simp only [Matrix.add_apply, hprod_apply] at he4
  have hrhs4 : u * (v * w) = (v * u) * w ∨ v * (u * w) = (v * u) * w := by
    by_contra hneither
    push Not at hneither
    have h0 : (if v * (u * w) = (v * u) * w then (1 : ℂ) else 0) +
        (if u * (v * w) = (v * u) * w then 1 else 0) = 0 := by
      simp [hneither.2, hneither.1]
    have hpos : relAdjMatrix ℂ (hatRel (u * v)) w ((v * u) * w) +
        relAdjMatrix ℂ (hatRel (v * u)) w ((v * u) * w) ≠ 0 := by
      rw [relAdjMatrix_apply_of_mem (r := hatRel (v * u)) (mem_hatRel_iff.mpr rfl)]
      by_cases hmem : (w, (v * u) * w) ∈ hatRel (u * v)
      · rw [relAdjMatrix_apply_of_mem hmem]; norm_num
      · rw [relAdjMatrix_apply_of_notMem hmem]; norm_num
    exact hpos (he4.symm.trans h0)
  rcases hrhs3 with h3 | h3 <;> rcases hrhs4 with h4 | h4
  · have hcom : (u * v) * w = (v * u) * w := h3.symm.trans h4
    rcases hrhs2 with h2 | h2
    · exact Or.inl ⟨h3, h2.trans hcom⟩
    · exact Or.inl ⟨h3, h2⟩
  · exact Or.inl ⟨h3, h4⟩
  · exact Or.inr ⟨h4, h3⟩
  · have hcom : (u * v) * w = (v * u) * w := h3.symm.trans h4
    rcases hrhs1 with h1 | h1
    · exact Or.inl ⟨h1, h4⟩
    · exact Or.inl ⟨h1.trans hcom.symm, h4⟩

/-- The set $\mathfrak{a}(u, v) = \{w \in L \mid u \cdot (v \cdot w) = (u \cdot v) \cdot w\}$
(L562). -/
def assocSet {L : Type*} [Mul L] (u v : L) : Set L :=
  {w : L | u * (v * w) = (u * v) * w}

@[simp] lemma mem_assocSet_iff {L : Type*} [Mul L] {u v w : L} :
    w ∈ assocSet u v ↔ u * (v * w) = (u * v) * w := Iff.rfl

lemma one_mem_assocSet {L : Type*} [Loop L] (u v : L) : (1 : L) ∈ assocSet u v := by
  simp

lemma assocSet_symm (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S) (ω₀ : Ω)
    (u v : S) :
    let _ := pointedLoop hJ hreg ω₀
    assocSet u v = assocSet v u := by
  dsimp only
  let _ := pointedLoop hJ hreg ω₀
  have hs : ∀ a b w : S, w ∈ assocSet a b → w ∈ assocSet b a := by
    intro a b w hw
    rcases (eq_jordan_mul_and_c_assoc hJ hreg ω₀ a b w) with ⟨_, hba⟩ | ⟨hab, hba⟩
    · exact hba
    · exact hba.trans (hw.symm.trans hab)
  ext w
  exact ⟨hs u v w, hs v u w⟩

/-- **Proposition (L568)** (`commute`):
(a) If $u \diamond v = v \diamond u$, then $\ell_u \ell_v = \ell_v \ell_u = \ell_{u \diamond v}$
and $\mathfrak{a}(u, v) = S$.
(b) If $u \diamond v \neq v \diamond u$, then $\ell_u(\ell_v(w)) \neq \ell_v(\ell_u(w))$ for all $w$
and the relational compositions $\ell_u \ell_v$ and $\ell_v \ell_u$ are disjoint. -/
theorem prop_L568 (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S) (ω₀ : Ω)
    (u v : S) :
    let _ := pointedLoop hJ hreg ω₀
    (u * v = v * u →
      Quasigroup.leftMulPerm u * Quasigroup.leftMulPerm v =
        Quasigroup.leftMulPerm v * Quasigroup.leftMulPerm u ∧
      Quasigroup.leftMulPerm u * Quasigroup.leftMulPerm v = Quasigroup.leftMulPerm (u * v) ∧
      assocSet u v = Set.univ) ∧
    (u * v ≠ v * u →
      (∀ w : S, u * (v * w) ≠ v * (u * w)) ∧
      Disjoint (relComp (hatRel v) (hatRel u)) (relComp (hatRel u) (hatRel v))) := by
  dsimp only
  let _ := pointedLoop hJ hreg ω₀
  refine ⟨fun huv ↦ ?_, fun hne ↦ ?_⟩
  · have hall : ∀ w : S, u * (v * w) = (u * v) * w ∧ v * (u * w) = (u * v) * w := by
      intro w
      rcases eq_jordan_mul_and_c_assoc hJ hreg ω₀ u v w with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by rwa [← huv] at h2⟩
      · exact ⟨by rwa [← huv] at h1, h2⟩
    refine ⟨?_, ?_, Set.eq_univ_iff_forall.mpr fun w ↦ (hall w).1⟩
    · refine Equiv.ext fun w ↦ ?_
      simp only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply]
      exact (hall w).1.trans (hall w).2.symm
    · refine Equiv.ext fun w ↦ ?_
      simp only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply]
      exact (hall w).1
  · have hpt : ∀ w : S, u * (v * w) ≠ v * (u * w) := fun w heq ↦ by
      have hmul : (u * v) * w = (v * u) * w := by
        rcases eq_jordan_mul_and_c_assoc hJ hreg ω₀ u v w with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1.symm.trans (heq.trans h2)
        · exact (h2.symm.trans (heq.symm.trans h1))
      exact hne (Quasigroup.mul_right_cancel hmul)
    refine ⟨hpt, Set.disjoint_left.mpr fun ⟨w, y⟩ h1 h2 ↦ ?_⟩
    rcases h1 with ⟨z₁, hz₁, hy₁⟩
    rcases h2 with ⟨z₂, hz₂, hy₂⟩
    simp only [mem_hatRel_iff] at hz₁ hy₁ hz₂ hy₂
    exact hpt w (by rw [hz₁, hy₁, hz₂, hy₂])

/-- **Proposition (L582)** (`part`): For $u, v \in S$ and $\mathfrak{a} = \mathfrak{a}(u, v)$:
(a) $(u \diamond v) \diamond w = u \diamond (v \diamond w)$ for $w \in \mathfrak{a}$ and
$v \diamond (u \diamond w)$ for $w \notin \mathfrak{a}$ (equivalently
$\ell_{u \diamond v} = \ell_u \ell_v 1_{\mathfrak{a}} \cup
\ell_v \ell_u 1_{\overline{\mathfrak{a}}}$);
(b) $\mathfrak{a}$ is invariant under both $\ell_u$ and $\ell_v$. -/
theorem prop_L582 (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S) (ω₀ : Ω)
    (u v : S) :
    let _ := pointedLoop hJ hreg ω₀
    let 𝔞 := assocSet u v
    ((∀ w ∈ 𝔞, (u * v) * w = u * (v * w)) ∧
      (∀ w ∉ 𝔞, (u * v) * w = v * (u * w)) ∧
      hatRel (u * v) =
        (relComp (hatRel v) (hatRel u) ∩ 𝔞 ×ˢ Set.univ) ∪
          (relComp (hatRel u) (hatRel v) ∩ 𝔞ᶜ ×ˢ Set.univ)) ∧
    (Quasigroup.leftMulPerm u '' 𝔞 = 𝔞 ∧ Quasigroup.leftMulPerm v '' 𝔞 = 𝔞) := by
  dsimp only
  let _ := pointedLoop hJ hreg ω₀
  have ha : ∀ a b : S,
      (∀ w ∈ assocSet a b, (a * b) * w = a * (b * w)) ∧
      (∀ w ∉ assocSet a b, (a * b) * w = b * (a * w)) := by
    intro a b
    refine ⟨fun w hw ↦ hw.symm, fun w hw ↦ ?_⟩
    rcases eq_jordan_mul_and_c_assoc hJ hreg ω₀ a b w with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 hw
    · exact h2.symm
  have hpart_a :
      (∀ w ∈ assocSet u v, (u * v) * w = u * (v * w)) ∧
      (∀ w ∉ assocSet u v, (u * v) * w = v * (u * w)) ∧
      hatRel (u * v) =
        (relComp (hatRel v) (hatRel u) ∩ assocSet u v ×ˢ Set.univ) ∪
          (relComp (hatRel u) (hatRel v) ∩ (assocSet u v)ᶜ ×ˢ Set.univ) := by
    refine ⟨(ha u v).1, (ha u v).2, ?_⟩
    ext ⟨w, y⟩
    by_cases hw : w ∈ assocSet u v
    · simp only [mem_hatRel_iff, Set.mem_union, Set.mem_inter_iff, mem_relComp_iff,
        Set.mem_prod, Set.mem_univ, and_true, Set.mem_compl_iff]
      constructor
      · intro h
        left
        refine ⟨⟨v * w, rfl, ?_⟩, hw⟩
        rw [← (ha u v).1 w hw, h]
      · rintro (⟨⟨z, hz, hy⟩, _⟩ | ⟨_, hnot⟩)
        · rw [(ha u v).1 w hw, hz, hy]
        · exact absurd hw hnot
    · simp only [mem_hatRel_iff, Set.mem_union, Set.mem_inter_iff, mem_relComp_iff,
        Set.mem_prod, Set.mem_univ, and_true, Set.mem_compl_iff]
      constructor
      · intro h
        right
        refine ⟨⟨u * w, rfl, ?_⟩, hw⟩
        rw [← (ha u v).2 w hw, h]
      · rintro (⟨_, hmem⟩ | ⟨⟨z, hz, hy⟩, _⟩)
        · exact absurd hmem hw
        · rw [(ha u v).2 w hw, hz, hy]
  have hinv : ∀ a b : S, Quasigroup.leftMulPerm a '' assocSet a b = assocSet a b := by
    intro a b
    by_cases hab : a * b = b * a
    · rw [(prop_L568 hJ hreg ω₀ a b).1 hab |>.2.2]
      exact Set.image_univ_of_surjective (Quasigroup.leftMulPerm a).surjective
    · let a' := relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1) a
      have ha'a : ∀ y : S, a' * (a * y) = y := (prop_L507 hJ hreg ω₀).2.2.1 a
      have haa' : ∀ y : S, a * (a' * y) = y := pointedLoop_mul_relTranspose hJ hreg ω₀ a
      have ha'ab : a' * (a * b) = b := ha'a b
      have hdisj := (prop_L568 hJ hreg ω₀ a b).2 hab |>.1
      have hcomp_out : ∀ x ∉ assocSet a b, a' * x ∉ assocSet a b := by
        intro x hx
        rcases eq_jordan_mul_and_c_assoc hJ hreg ω₀ a' (a * b) x with ⟨h1, _⟩ | ⟨_, h2⟩
        · have hbx : b * x = a' * ((a * b) * x) := (congrArg (· * x) ha'ab).symm.trans h1.symm
          rw [(ha a b).2 x hx] at hbx
          have hcontr := congrArg (a * ·) hbx
          rw [haa'] at hcontr
          exact absurd hcontr (hdisj x)
        · have hbx : b * x = (a * b) * (a' * x) := (congrArg (· * x) ha'ab).symm.trans h2.symm
          intro ha'x
          rw [(ha a b).1 (a' * x) ha'x] at hbx
          have hx_eq : x = a * (a' * x) := (haa' x).symm
          have hcontr : b * (a * (a' * x)) = a * (b * (a' * x)) := by
            conv_lhs => rw [← hx_eq]
            exact hbx
          exact hdisj (a' * x) hcontr.symm
      classical
      let _ : Fintype S := (IsRelJordanConfig.isRelRainbow hJ.1.1).finite.fintype
      let g := Quasigroup.leftMulPerm a'
      have hgf : ∀ x : S, g (Quasigroup.leftMulPerm a x) = x := fun x ↦ by
        simp only [g, Quasigroup.leftMulPerm_apply]
        exact ha'a x
      have hfg : ∀ x : S, Quasigroup.leftMulPerm a (g x) = x := fun x ↦ by
        simp only [g, Quasigroup.leftMulPerm_apply]
        exact haa' x
      let fout : Finset S := Finset.univ.filter (fun x : S ↦ x ∉ assocSet a b)
      have himg_sub : fout.image g ⊆ fout := by
        intro y hy
        rw [Finset.mem_image] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hcomp_out x (Finset.mem_filter.mp hx).2⟩
      have himg_eq : fout.image g = fout :=
        Finset.eq_of_subset_of_card_le himg_sub
          (by rw [Finset.card_image_of_injective _ g.injective])
      have hg_iff : ∀ y : S, g y ∈ assocSet a b ↔ y ∈ assocSet a b := by
        intro y
        constructor
        · intro hgy
          by_contra hy
          exact hcomp_out y hy hgy
        · intro hy
          by_contra hgy
          have hmem : g y ∈ fout.image g := by
            rw [himg_eq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgy⟩
          rw [Finset.mem_image] at hmem
          rcases hmem with ⟨z, hz, hgz⟩
          exact (Finset.mem_filter.mp hz).2 (g.injective hgz ▸ hy)
      ext z
      refine ⟨?_, fun hz ↦ ⟨g z, (hg_iff z).mpr hz, hfg z⟩⟩
      rintro ⟨x, hx, rfl⟩
      exact (hg_iff _).mp (by simpa only [hgf x] using hx)
  refine ⟨hpart_a, hinv u v, ?_⟩
  rw [assocSet_symm hJ hreg ω₀ u v]
  exact hinv v u

/-- **Corollary (L629, membership part)**: $u, v, u^t, v^t \in \mathfrak{a}(u, v)$ and
$\mathfrak{a}(u, v)$ is invariant under $\ell_{u^t}$ and $\ell_{v^t}$. -/
theorem cor_L629_mem (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S) (ω₀ : Ω)
    (u v : S) :
    let _ := pointedLoop hJ hreg ω₀
    let 𝔞 := assocSet u v
    let τ := relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1)
    u ∈ 𝔞 ∧ v ∈ 𝔞 ∧ τ u ∈ 𝔞 ∧ τ v ∈ 𝔞 ∧
      Quasigroup.leftMulPerm (τ u) '' 𝔞 = 𝔞 ∧
      Quasigroup.leftMulPerm (τ v) '' 𝔞 = 𝔞 := by
  dsimp only
  let _ := pointedLoop hJ hreg ω₀
  let τ := relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1)
  have hpart := (prop_L582 hJ hreg ω₀ u v).2
  have hu_mem : u ∈ assocSet u v := by
    have h1 : Quasigroup.leftMulPerm u 1 ∈ Quasigroup.leftMulPerm u '' assocSet u v :=
      ⟨1, one_mem_assocSet u v, rfl⟩
    rw [hpart.1, Quasigroup.leftMulPerm_apply, mul_one] at h1
    exact h1
  have hv_mem : v ∈ assocSet u v := by
    have h1 : Quasigroup.leftMulPerm v 1 ∈ Quasigroup.leftMulPerm v '' assocSet u v :=
      ⟨1, one_mem_assocSet u v, rfl⟩
    rw [hpart.2, Quasigroup.leftMulPerm_apply, mul_one] at h1
    exact h1
  have hinv_img : ∀ a : S, Quasigroup.leftMulPerm a '' assocSet u v = assocSet u v →
      Quasigroup.leftMulPerm (τ a) '' assocSet u v = assocSet u v := by
    intro a ha_img
    have haa' : ∀ y : S, a * (τ a * y) = y := pointedLoop_mul_relTranspose hJ hreg ω₀ a
    have ha'a : ∀ y : S, τ a * (a * y) = y := (prop_L507 hJ hreg ω₀).2.2.1 a
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hmem : a * (τ a * w) ∈ assocSet u v := by
        rw [haa']; exact hw
      rw [← ha_img] at hmem
      rcases hmem with ⟨y, hy, hy_eq⟩
      rw [Quasigroup.leftMulPerm_apply] at hy_eq ⊢
      have h := Quasigroup.mul_left_cancel hy_eq
      rwa [← h]
    · intro hz
      refine ⟨a * z, ?_, ?_⟩
      · rw [← ha_img]; exact ⟨z, hz, rfl⟩
      · exact ha'a z
  have hu'_img := hinv_img u hpart.1
  have hv'_img := hinv_img v hpart.2
  have hu'_mem : τ u ∈ assocSet u v := by
    have h1 : Quasigroup.leftMulPerm (τ u) 1 ∈ Quasigroup.leftMulPerm (τ u) '' assocSet u v :=
      ⟨1, one_mem_assocSet u v, rfl⟩
    rw [hu'_img, Quasigroup.leftMulPerm_apply, mul_one] at h1
    exact h1
  have hv'_mem : τ v ∈ assocSet u v := by
    have h1 : Quasigroup.leftMulPerm (τ v) 1 ∈ Quasigroup.leftMulPerm (τ v) '' assocSet u v :=
      ⟨1, one_mem_assocSet u v, rfl⟩
    rw [hv'_img, Quasigroup.leftMulPerm_apply, mul_one] at h1
    exact h1
  exact ⟨hu_mem, hv_mem, hu'_mem, hv'_mem, hu'_img, hv'_img⟩

/-- **Proposition (L631)** (`inverse`): $(v \diamond u)^t = u^t \diamond v^t$ for all $u, v \in S$.
-/
theorem prop_L631 (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S) (ω₀ : Ω)
    (u v : S) :
    let _ := pointedLoop hJ hreg ω₀
    relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1) (v * u) =
      relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1) u *
        relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1) v := by
  dsimp only
  let _ := pointedLoop hJ hreg ω₀
  let τ := relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1)
  have hmul_rt : ∀ a y : S, a * (τ a * y) = y := pointedLoop_mul_relTranspose hJ hreg ω₀
  have hcor := cor_L629_mem hJ hreg ω₀ u v
  have huv'_mem : τ u * τ v ∈ assocSet u v := by
    rw [← hcor.2.2.2.2.1]
    exact ⟨τ v, hcor.2.2.2.1, rfl⟩
  rw [assocSet_symm hJ hreg ω₀ u v] at huv'_mem
  have hprod_one : (v * u) * (τ u * τ v) = 1 := by
    calc (v * u) * (τ u * τ v) = v * (u * (τ u * τ v)) := huv'_mem.symm
      _ = v * τ v := congrArg (v * ·) (hmul_rt u (τ v))
      _ = 1 := by simpa only [mul_one] using hmul_rt v 1
  have hvu_one : (v * u) * τ (v * u) = 1 := by
    simpa only [mul_one] using hmul_rt (v * u) 1
  exact Quasigroup.mul_left_cancel (hvu_one.trans hprod_one.symm)

/-- **Proposition (L638)** (`alt`): $(S, \diamond)$ is an alternative and flexible loop:
$(u \diamond u) \diamond v = u \diamond (u \diamond v)$,
$(v \diamond u) \diamond u = v \diamond (u \diamond u)$, and
$(u \diamond v) \diamond u = u \diamond (v \diamond u)$. -/
theorem prop_L638 (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S) (ω₀ : Ω) :
    let _ := pointedLoop hJ hreg ω₀
    IsAlternative S ∧ IsFlexible S ∧
      (∀ u v : S, (u * u) * v = u * (u * v)) ∧
      (∀ u v : S, (v * u) * u = v * (u * u)) ∧
      (∀ u v : S, (u * v) * u = u * (v * u)) := by
  dsimp only
  let _ := pointedLoop hJ hreg ω₀
  have hL : ∀ u v : S, (u * u) * v = u * (u * v) := fun u v ↦ by
    rcases eq_jordan_mul_and_c_assoc hJ hreg ω₀ u u v with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.symm
    · exact h.symm
  have hR : ∀ u v : S, (v * u) * u = v * (u * u) := fun u v ↦
    ((cor_L629_mem hJ hreg ω₀ v u).2.1).symm
  have hM : ∀ u v : S, (u * v) * u = u * (v * u) := fun u v ↦
    ((cor_L629_mem hJ hreg ω₀ u v).1).symm
  exact ⟨{ left_alt := hL, right_alt := fun x y ↦ hR y x }, ⟨hM⟩, hL, hR, hM⟩

private lemma relAdjMatrix_hatRel_mul_apply {L : Type*} [Mul L] [Fintype L] [DecidableEq L]
    (a b x y : L) :
    (relAdjMatrix ℂ (hatRel a) * relAdjMatrix ℂ (hatRel b)) x y =
      if b * (a * x) = y then (1 : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  have hsum : ∑ z : L, relAdjMatrix ℂ (hatRel a) x z * relAdjMatrix ℂ (hatRel b) z y =
      relAdjMatrix ℂ (hatRel a) x (a * x) * relAdjMatrix ℂ (hatRel b) (a * x) y := by
    refine Finset.sum_eq_single (a * x) (fun z _ hz ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
    rw [relAdjMatrix_apply_of_notMem fun hm ↦ hz (mem_hatRel_iff.mp hm).symm, zero_mul]
  rw [hsum, relAdjMatrix_apply_of_mem (mem_hatRel_iff.mpr rfl), one_mul]
  by_cases h : b * (a * x) = y
  · simp [h, relAdjMatrix_apply_of_mem]
  · simp [h, relAdjMatrix_apply_of_notMem]

/-- **Proposition (L652)** (`moufang`): $(S, \diamond)$ is a Moufang loop. -/
theorem prop_L652 (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S) (ω₀ : Ω) :
    let _ := pointedLoop hJ hreg ω₀
    Loop.IsMoufang S := by
  classical
  cases nonempty_fintype Ω
  dsimp only
  let _ := pointedLoop hJ hreg ω₀
  let _ : Fintype S := (IsRelJordanConfig.isRelRainbow hJ.1.1).finite.fintype
  have hJL := isThinRelJordanScheme_hatRelSet_pointed hJ hreg ω₀
  have hS_L : IsRelJordanConfig (hatRelSet S) := hJL.1.1
  have hLB : Loop.IsLeftBol S := by
    rw [Loop.isLeftBol_iff]
    intro y z x
    let M : Matrix S S ℂ :=
      relAdjMatrix ℂ (hatRel y) * relAdjMatrix ℂ (hatRel z) * relAdjMatrix ℂ (hatRel y)
    have hM_mem : M ∈ coherentJordanAlgebra ℂ hS_L := by
      refine (coherentJordanAlgebra ℂ hS_L).mul_mul_self_mem ?_ ?_ <;>
        rw [← CoherentJordanAlgebra.mem_toRainbowAlgebra, toRainbowAlgebra_coherentJordanAlgebra]
      · exact relAdjMatrix_mem_rainbowAlgebra ℂ _ ⟨y, rfl⟩
      · exact relAdjMatrix_mem_rainbowAlgebra ℂ _ ⟨z, rfl⟩
    rw [← CoherentJordanAlgebra.mem_toRainbowAlgebra, toRainbowAlgebra_coherentJordanAlgebra,
      mem_rainbowAlgebra_iff] at hM_mem
    have hM_apply : ∀ a b : S, M a b = if y * (z * (y * a)) = b then (1 : ℂ) else 0 := by
      intro a b
      dsimp only [M]
      rw [Matrix.mul_apply]
      have hsum : ∑ t : S, (relAdjMatrix ℂ (hatRel y) * relAdjMatrix ℂ (hatRel z)) a t *
          relAdjMatrix ℂ (hatRel y) t b =
          (relAdjMatrix ℂ (hatRel y) * relAdjMatrix ℂ (hatRel z)) a (z * (y * a)) *
            relAdjMatrix ℂ (hatRel y) (z * (y * a)) b := by
        refine Finset.sum_eq_single (z * (y * a)) (fun t _ ht ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
        rw [relAdjMatrix_hatRel_mul_apply]; simp [ht.symm]
      rw [hsum, relAdjMatrix_hatRel_mul_apply]
      simp only [↓reduceIte, one_mul]
      by_cases h : y * (z * (y * a)) = b
      · simp [h, relAdjMatrix_apply_of_mem]
      · simp [h, relAdjMatrix_apply_of_notMem]
    let w := y * (z * y)
    have hpair : relAt (hatRelSet S) (1 : S) w = relAt (hatRelSet S) x (w * x) := by
      have hm1 : ((1 : S), w) ∈ hatRel w := mem_hatRel_iff.mpr (mul_one w)
      have hm2 : (x, w * x) ∈ hatRel w := mem_hatRel_iff.mpr rfl
      rw [← (IsRelJordanConfig.isRelRainbow hS_L).relAt_unique ⟨w, rfl⟩ hm1,
        ← (IsRelJordanConfig.isRelRainbow hS_L).relAt_unique ⟨w, rfl⟩ hm2]
    have heq := pairSetoid_span_relAdj ℂ (IsRelJordanConfig.isRelRainbow hS_L)
      (p := ((1 : S), w)) (q := (x, w * x)) hpair M hM_mem
    rw [hM_apply, hM_apply] at heq
    by_contra hne
    simp [w, hne] at heq
  have hRB : Loop.IsRightBol S := by
    rw [Loop.isRightBol_iff]
    intro y z x
    let τ := relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1)
    have hττ : ∀ a : S, τ (τ a) = a := fun a ↦ by
      change (τ * τ) a = a
      rw [relTransposePerm_mul_self (IsRelJordanConfig.isRelRainbow hJ.1.1),
        Equiv.Perm.coe_one, id_eq]
    have hτmul : ∀ a b : S, τ (a * b) = τ b * τ a := fun a b ↦
      prop_L631 hJ hreg ω₀ b a
    have hbol := Loop.isLeftBol_iff.mp hLB (τ y) (τ z) (τ x)
    have hlhs : τ (τ y * (τ z * (τ y * τ x))) = ((x * y) * z) * y := by
      simp only [hτmul, hττ]
    have hrhs : τ ((τ y * (τ z * τ y)) * τ x) = x * ((y * z) * y) := by
      simp only [hτmul, hττ]
    rw [← hlhs, ← hrhs, hbol]
  exact Loop.isMoufang_iff_leftBol_and_rightBol.mpr ⟨hLB, hRB⟩

/-- **Corollary (L629, subloop closure)**: In $(S, \diamond)$, the subloop generated by $\{u, v\}$
is contained in $\mathfrak{a}(u, v)$. -/
theorem cor_L629_subloopClosure (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S)
    (ω₀ : Ω) (u v : S) :
    let _ := pointedLoop hJ hreg ω₀
    Loop.subloopClosure ({u, v} : Set S) ⊆ assocSet u v := by
  dsimp only
  let _ := pointedLoop hJ hreg ω₀
  have hM := prop_L652 hJ hreg ω₀
  intro w hw
  have hu : u ∈ Loop.subloopClosure ({u, v} : Set S) :=
    Loop.subset_subloopClosure ({u, v} : Set S) (Or.inl rfl)
  have hv : v ∈ Loop.subloopClosure ({u, v} : Set S) :=
    Loop.subset_subloopClosure ({u, v} : Set S) (Or.inr rfl)
  exact (hM.mul_assoc_of_two_gen u v hu hv hw).symm

/-- **Proposition (L682)**: If $(\Omega, S)$ is a thin symmetric Jordan scheme, then $(S, \diamond)$
is an elementary abelian $2$-group and $(\Omega, S)$ is a symmetric association scheme. -/
theorem prop_L682 (hJ : IsThinRelJordanScheme S) (hsym : IsSymmetricRelRainbow S) (ω₀ : Ω) :
    let hreg := hJ.1.isRegular_of_isSymmetric hsym
    let _ := pointedLoop hJ hreg ω₀
    Loop.IsCommutative S ∧
      (∀ a b c : S, (a * b) * c = a * (b * c)) ∧
      (∀ a : S, a * a = 1) ∧
      (∃ G : CommGroup S, (∀ a b : S, G.mul a b = a * b) ∧ G.one = (1 : S)) ∧
      IsRelCoherentConfig S ∧
      IsSymmetricRelRainbow S := by
  classical
  cases nonempty_fintype Ω
  dsimp only
  have hreg := hJ.1.isRegular_of_isSymmetric hsym
  let _ := pointedLoop hJ hreg ω₀
  let _ : Fintype S := (IsRelJordanConfig.isRelRainbow hJ.1.1).finite.fintype
  have hM := prop_L652 hJ hreg ω₀
  have hsq : ∀ a : S, a * a = 1 := fun a ↦ by
    have hτ : relTransposePerm (IsRelJordanConfig.isRelRainbow hJ.1.1) a = a :=
      Subtype.ext
        ((relTransposePerm_apply (IsRelJordanConfig.isRelRainbow hJ.1.1) a).trans (hsym a.1 a.2))
    have hinv := (prop_L507 hJ hreg ω₀).2.1 a
    rwa [hτ] at hinv
  have hassoc : ∀ a b c : S, (a * b) * c = a * (b * c) := hM.mul_assoc_of_sq_eq_one hsq
  have hcomm := hM.isCommutative_of_sq_eq_one hsq
  have hC_hat : IsRelCoherentConfig (hatRelSet S) := by
    have hJL := isThinRelJordanScheme_hatRelSet_pointed hJ hreg ω₀
    rw [isRelCoherentConfig_iff_mul_mem (IsRelJordanConfig.isRelRainbow hJL.1.1)]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have hmul : relAdjMatrix ℂ (hatRel a) * relAdjMatrix ℂ (hatRel b) =
        relAdjMatrix ℂ (hatRel (b * a)) := by
      ext x y
      rw [relAdjMatrix_hatRel_mul_apply, ← hassoc b a x]
      by_cases h : (b * a) * x = y
      · simp [h, relAdjMatrix_apply_of_mem]
      · simp [h, relAdjMatrix_apply_of_notMem]
    rw [hmul]
    exact relAdjMatrix_mem_rainbowAlgebra ℂ _ ⟨b * a, rfl⟩
  have hC : IsRelCoherentConfig S :=
    (hatRelSetIsoPointed hJ hreg ω₀).isRelCoherentConfig_iff.mp hC_hat
  refine ⟨hcomm, hassoc, hsq, ⟨hM.commGroupOfSqEqOne hsq, fun _ _ ↦ rfl, rfl⟩, hC, hsym⟩

end MoufangProof

end Papers.arxiv_2509_04068
