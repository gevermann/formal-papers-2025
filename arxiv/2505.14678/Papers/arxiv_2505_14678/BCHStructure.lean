module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth Speight, Scott Zimmerman,
   "Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot
   Groups", arXiv:2505.14678v1, https://arxiv.org/abs/2505.14678. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.ScatteringDiagram.NilpotentBCH
public import PaperLib.Geometry.SubRiemannian.CarnotAlgebra
public import PaperLib.Geometry.SubRiemannian.CarnotWord
public import Mathlib.Algebra.MvPolynomial.Variables

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Nilpotent
import TauCeti.Algebra.Lie.Free.Grading
import TauCeti.Algebra.Lie.Rat
import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic

/-!
# Adapted Carnot Bases and BCH Polynomial Group Law Structure

This module formalizes adapted bases of stratified Carnot Lie algebras and the polynomial structure
of the Baker--Campbell--Hausdorff group law in exponential coordinates of the first kind on
`TauCeti.NilpotentBCHGroup 𝔤` from Gareth Speight and Scott Zimmerman, *Directional Pliability,
Whitney Extension, and Lusin Approximation for Curves in Carnot Groups* (`arXiv:2505.14678v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2505.14678».AdaptedCarnotBasis`: adapted `ℝ`-basis of a stratified Carnot Lie
  algebra ordered by non-decreasing stratum weights `d : Fin n → ℕ` in `{1, ..., s}`, instantiated
  on the 3D Heisenberg Lie algebra via `AdaptedCarnotBasis.heisenbergAdaptedBasis`.
- `Papers.«arxiv-2505.14678».bch_groupLaw_structure`: in exponential coordinates of the first kind,
  `(x * y)_i = x_i + y_i + Q_i(x, y)` where `Q_i = 0` on the horizontal layer (`i < horRank`),
  `Q_i` lies in the antisymmetric polynomial ideal `⟨x_j y_ℓ - x_ℓ y_j : j, ℓ < i⟩` for
  `i ≥ horRank`, `Q_i` is weighted-homogeneous of degree `d_i`, and `Q_i` depends only on variables
  of homogeneity strictly less than `d_i`.

## Source correspondence

- `main.tex` (`arXiv:2505.14678v1`), Section 2.1 (lines 227--310):
  - `\label{p-structure}`: `AdaptedCarnotBasis`, `bch_groupLaw_structure`.
-/

@[expose] public section

open Function Set
open scoped NNReal TensorProduct DirectSum

namespace Papers.arxiv_2505_14678

/-! ### 1. Adapted Carnot Bases -/

/-- An **adapted basis** of a stratified real Carnot Lie algebra `𝔤` of step `s`: an `ℝ`-basis
`basis : Module.Basis (Fin n) ℝ 𝔤` ordered by non-decreasing stratum weights `d : Fin n → ℕ` in
`{1, ..., s}` with `basis i ∈ V (d i)` and horizontal dimension `horRank = #{i | d i = 1}`. -/
structure AdaptedCarnotBasis (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (V : ℕ → Submodule ℝ 𝔤) [GradedLieAlgebra V] (s n : ℕ) where
  /-- `V` is a Carnot stratification of `𝔤` of step at most `s`. -/
  isStratification : LieAlgebra.IsCarnotStratification V s
  /-- Underlying `ℝ`-basis `X_1, ..., X_n` of `𝔤`. -/
  basis : Module.Basis (Fin n) ℝ 𝔤
  /-- Stratum weight `d_i ∈ {1, ..., s}` of the `i`-th basis element. -/
  d : Fin n → ℕ
  /-- Non-decreasing ordering of weights: `i ≤ j → d i ≤ d j`. -/
  d_mono : Monotone d
  /-- Each basis element `X_i` lies in stratum `V (d_i)`. -/
  basis_mem : ∀ i : Fin n, basis i ∈ V (d i)
  /-- Every weight is at least `1`. -/
  one_le_d : ∀ i : Fin n, 1 ≤ d i
  /-- Every weight is at most `s`. -/
  d_le_step : ∀ i : Fin n, d i ≤ s

namespace AdaptedCarnotBasis

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {V : ℕ → Submodule ℝ 𝔤} [GradedLieAlgebra V] {s n : ℕ}

/-- Dimension `r` of the horizontal layer `{i : Fin n | d i = 1}`. -/
noncomputable def horRank (B : AdaptedCarnotBasis 𝔤 V s n) : ℕ :=
  Nat.card {i : Fin n | B.d i = 1}

/-- Definitional unfolding of `AdaptedCarnotBasis.horRank`. -/
theorem horRank_def (B : AdaptedCarnotBasis 𝔤 V s n) :
    B.horRank = Nat.card {i : Fin n | B.d i = 1} := rfl

/-- Because `d` is non-decreasing with `1 ≤ d i`, `i.val < B.horRank` iff `B.d i = 1`. -/
theorem val_lt_horRank_iff (B : AdaptedCarnotBasis 𝔤 V s n) (i : Fin n) :
    i.val < B.horRank ↔ B.d i = 1 := by
  have hcard : B.horRank = (Finset.univ.filter (fun j : Fin n ↦ B.d j = 1)).card := by
    rw [horRank_def, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    congr 1; ext j; simp
  rw [hcard]
  constructor
  · intro hlt
    by_contra hne
    have hgt : 1 < B.d i := lt_of_le_of_ne (B.one_le_d i) (Ne.symm hne)
    have hsub : Finset.univ.filter (fun j : Fin n ↦ B.d j = 1) ⊆
        Finset.univ.filter (fun j : Fin n ↦ j.val < i.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hge)
      have := B.d_mono hij
      omega
    have hle := Finset.card_le_card hsub
    have hci : (Finset.univ.filter (fun j : Fin n ↦ j.val < i.val)).card = i.val := by
      have heq : Finset.univ.filter (fun j : Fin n ↦ j.val < i.val) = Finset.Iio i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
          Fin.lt_def]
      rw [heq, Fin.card_Iio]
    omega
  · intro hd1
    have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin n ↦ B.d j = 1) := by
      intro j hj
      simp only [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hle := B.d_mono hj
      have hge := B.one_le_d j
      omega
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hle
    omega

/-- Complementary characterization: `B.horRank ≤ i.val ↔ 2 ≤ B.d i`. -/
theorem horRank_le_val_iff (B : AdaptedCarnotBasis 𝔤 V s n) (i : Fin n) :
    B.horRank ≤ i.val ↔ 2 ≤ B.d i := by
  rw [← not_lt, B.val_lt_horRank_iff]
  have h1 := B.one_le_d i
  omega

/-- Concrete non-vacuity witness: the standard 3D real Heisenberg basis is an adapted Carnot basis
of step `2` and dimension `3` with `horRank = 2`. -/
noncomputable def heisenbergAdaptedBasis :
    AdaptedCarnotBasis (TauCeti.heisenberg ℝ) (TauCeti.heisenbergCarnotStrata ℝ) 2 3 where
  isStratification := TauCeti.isCarnotStratification_heisenbergCarnotStrata ℝ
  basis := TauCeti.heisenbergBasis ℝ
  d := ![1, 1, 2]
  d_mono i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  basis_mem i := by
    fin_cases i <;> dsimp
    · rw [TauCeti.heisenbergBasis_zero, TauCeti.heisenbergCarnotStrata_one]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [TauCeti.heisenbergBasis_one, TauCeti.heisenbergCarnotStrata_one]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · rw [TauCeti.heisenbergBasis_two, TauCeti.heisenbergCarnotStrata_two]
      exact Submodule.subset_span (Set.mem_singleton _)
  one_le_d i := by fin_cases i <;> decide
  d_le_step i := by fin_cases i <;> decide

end AdaptedCarnotBasis

/-! ### 2. Polynomial Structure of the BCH Group Law -/

section BCHPolynomialStructure

attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def rightNestedFreeLie : List Bool → FreeLieAlgebra ℚ Bool
  | [] => ⁅FreeLieAlgebra.of ℚ false, FreeLieAlgebra.of ℚ true⁆
  | b :: bs => ⁅FreeLieAlgebra.of ℚ b, rightNestedFreeLie bs⁆

private theorem rightNestedFreeLie_span_ge_two :
    ∀ (m : ℕ), 2 ≤ m →
      TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ Bool m ≤
        Submodule.span ℚ {z : FreeLieAlgebra ℚ Bool |
          ∃ bs : List Bool, bs.length + 2 = m ∧ rightNestedFreeLie bs = z} := by
  let S : ℕ → Submodule ℚ (FreeLieAlgebra ℚ Bool) := fun m ↦
    Submodule.span ℚ {z : FreeLieAlgebra ℚ Bool |
      ∃ bs : List Bool, bs.length + 2 = m ∧ rightNestedFreeLie bs = z}
  have hcons : ∀ (b : Bool) {m : ℕ} {z : FreeLieAlgebra ℚ Bool},
      z ∈ S m → ⁅FreeLieAlgebra.of ℚ b, z⁆ ∈ S (m + 1) := fun b {m} {z} hz ↦ by
    refine Submodule.span_induction (p := fun z _ ↦ ⁅FreeLieAlgebra.of ℚ b, z⁆ ∈ S (m + 1))
      ?_ (by simp) (fun _ _ _ _ ha hb ↦ by rw [lie_add]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [lie_smul]; exact Submodule.smul_mem _ c ha) hz
    rintro _ ⟨bs, rfl, rfl⟩
    exact Submodule.subset_span ⟨b :: bs, by simp, rfl⟩
  have hword_ad : ∀ (u : FreeMagma Bool) {m : ℕ} {z : FreeLieAlgebra ℚ Bool},
      z ∈ S m → ⁅TauCeti.FreeLieAlgebra.word ℚ u, z⁆ ∈ S (u.length + m) := by
    intro u
    induction u with
    | ih1 b =>
      intro m z hz
      simpa [FreeMagma.length, Nat.add_comm 1 m] using hcons b hz
    | ih2 u₁ u₂ ih₁ ih₂ =>
      intro m z hz
      simp only [TauCeti.FreeLieAlgebra.word_mul, lie_lie, FreeMagma.length]
      apply sub_mem
      · simpa [Nat.add_assoc] using ih₁ (ih₂ hz)
      · simpa [Nat.add_assoc, Nat.add_left_comm] using ih₂ (ih₁ hz)
  have hword : ∀ w : FreeMagma Bool, 2 ≤ w.length →
      TauCeti.FreeLieAlgebra.word ℚ w ∈ S w.length := by
    intro w
    induction w with
    | ih1 _ => intro h; simp [FreeMagma.length] at h
    | ih2 u v ihu ihv =>
      intro hlen
      simp only [TauCeti.FreeLieAlgebra.word_mul, FreeMagma.length]
      by_cases hv : 2 ≤ v.length
      · exact hword_ad u (ihv hv)
      · have hv1 : v.length = 1 := by have := v.length_pos; omega
        by_cases hu : 2 ≤ u.length
        · rw [← lie_skew, Nat.add_comm]
          exact neg_mem (hword_ad v (ihu hu))
        · have hu1 : u.length = 1 := by have := u.length_pos; omega
          cases u with
          | mul a b =>
            have := a.length_pos; have := b.length_pos
            simp only [FreeMagma.length] at hu1; omega
          | of b₁ =>
            cases v with
            | mul a b =>
              have := a.length_pos; have := b.length_pos
              simp only [FreeMagma.length] at hv1; omega
            | of b₂ =>
              simp only [TauCeti.FreeLieAlgebra.word_of, FreeMagma.length]
              cases b₁ <;> cases b₂
              · simp
              · exact Submodule.subset_span ⟨[], rfl, rfl⟩
              · rw [← lie_skew]
                exact neg_mem (Submodule.subset_span ⟨[], rfl, rfl⟩)
              · simp
  intro m hm
  rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_def, Submodule.span_le]
  rintro _ ⟨w, rfl, rfl⟩
  exact hword w hm

private theorem freeLie_deg_one_eq_smul {z : FreeLieAlgebra ℚ Bool}
    (hz : z ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ Bool 1) :
    ∃ a b : ℚ, z = a • FreeLieAlgebra.of ℚ false + b • FreeLieAlgebra.of ℚ true := by
  rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_one] at hz
  refine Submodule.span_induction
    (p := fun z _ ↦ ∃ a b : ℚ, z = a • FreeLieAlgebra.of ℚ false + b • FreeLieAlgebra.of ℚ true)
    ?_ ⟨0, 0, by simp⟩
    (fun _ _ _ _ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦
      ⟨a₁ + a₂, b₁ + b₂, by rw [h₁, h₂, add_smul, add_smul]; abel⟩)
    (fun c _ _ ⟨a, b, h⟩ ↦ ⟨c * a, c * b, by rw [h, smul_add, smul_smul, smul_smul]⟩) hz
  rintro _ ⟨b, rfl⟩
  cases b
  · exact ⟨1, 0, by simp⟩
  · exact ⟨0, 1, by simp⟩

private noncomputable def liftTruncatedEnveloping
    {L₁ L₂ R : Type*} [CommRing R] [Algebra ℚ R]
    [LieRing L₁] [LieAlgebra ℚ L₁] [LieRing L₂] [LieAlgebra R L₂]
    {N₁ N₂ : ℕ} (hN : N₂ ≤ N₁)
    (f : L₁ → L₂) (hf_add : ∀ a b, f (a + b) = f a + f b)
    (hf_smul : ∀ (q : ℚ) a, TauCeti.truncatedEnvelopingLieHom R L₂ N₂ (f (q • a)) =
      q • TauCeti.truncatedEnvelopingLieHom R L₂ N₂ (f a))
    (hf_lie : ∀ a b, f ⁅a, b⁆ = ⁅f a, f b⁆) :
    TauCeti.TruncatedEnveloping ℚ L₁ N₁ →ₐ[ℚ] TauCeti.TruncatedEnveloping R L₂ N₂ :=
  let ψ_top : UniversalEnvelopingAlgebra ℚ L₁ →ₐ[ℚ] TauCeti.TruncatedEnveloping R L₂ N₂ :=
    UniversalEnvelopingAlgebra.lift ℚ
      { toFun := fun w ↦ TauCeti.truncatedEnvelopingLieHom R L₂ N₂ (f w)
        map_add' := fun a b ↦ by rw [hf_add, map_add]
        map_smul' := fun q a ↦ by rw [RingHom.id_apply, hf_smul]
        map_lie' := fun {a b} ↦ by rw [hf_lie, LieHom.map_lie] }
  TauCeti.truncatedEnvelopingLift ℚ L₁ ψ_top <| by
    refine (Ideal.pow_le_pow_right hN).trans ?_
    rw [TauCeti.envelopingAugIdeal_def,
      TauCeti.UniversalEnvelopingAlgebra.augmentation_toIdeal_pow_eq_span_range_ι_pow,
      Ideal.span_le]
    intro u hu
    obtain ⟨g, rfl⟩ := Set.mem_pow.mp hu
    choose h hh using fun j : Fin N₂ ↦ (g j).property
    have hprod :
        ψ_top ((List.ofFn fun j : Fin N₂ ↦ (g j : UniversalEnvelopingAlgebra ℚ L₁)).prod) =
          TauCeti.truncatedEnvelopingMk R L₂ N₂
            ((List.ofFn fun j : Fin N₂ ↦ UniversalEnvelopingAlgebra.ι R (f (h j))).prod) := by
      rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun j ↦ ?_))
      change ψ_top (g j : UniversalEnvelopingAlgebra ℚ L₁) = _
      rw [← hh j]; exact UniversalEnvelopingAlgebra.lift_ι_apply ℚ _ (h j)
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hprod,
      TauCeti.truncatedEnvelopingMk_eq_zero_iff, TauCeti.envelopingAugIdeal_def,
      TauCeti.UniversalEnvelopingAlgebra.augmentation_toIdeal_pow_eq_span_range_ι_pow]
    exact Ideal.subset_span (Set.mem_pow.mpr
      ⟨fun j ↦ ⟨UniversalEnvelopingAlgebra.ι R (f (h j)), ⟨f (h j), rfl⟩⟩, rfl⟩)

private theorem liftTruncatedEnveloping_lieHom
    {L₁ L₂ R : Type*} [CommRing R] [Algebra ℚ R]
    [LieRing L₁] [LieAlgebra ℚ L₁] [LieRing L₂] [LieAlgebra R L₂]
    {N₁ N₂ : ℕ} (hN : N₂ ≤ N₁)
    (f : L₁ → L₂) (hf_add : ∀ a b, f (a + b) = f a + f b)
    (hf_smul : ∀ (q : ℚ) a, TauCeti.truncatedEnvelopingLieHom R L₂ N₂ (f (q • a)) =
      q • TauCeti.truncatedEnvelopingLieHom R L₂ N₂ (f a))
    (hf_lie : ∀ a b, f ⁅a, b⁆ = ⁅f a, f b⁆) (w : L₁) :
    liftTruncatedEnveloping hN f hf_add hf_smul hf_lie
      (TauCeti.truncatedEnvelopingLieHom ℚ L₁ N₁ w) =
      TauCeti.truncatedEnvelopingLieHom R L₂ N₂ (f w) := by
  dsimp only [liftTruncatedEnveloping]
  rw [TauCeti.truncatedEnvelopingLift_lieHom]
  exact UniversalEnvelopingAlgebra.lift_ι_apply ℚ _ w

private theorem bchMul_freeTwo_coeff_one {N : ℕ} (hN : 2 ≤ N) :
    let F := FreeLieAlgebra ℚ Bool
    let H := TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ Bool
    ∀ Z : F,
      TauCeti.truncatedEnvelopingLieHom ℚ F N Z =
        IsNilpotent.log
          (IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom ℚ F N (FreeLieAlgebra.of ℚ false)) *
            IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom ℚ F N (FreeLieAlgebra.of ℚ true))) →
      TauCeti.homogeneousComponent H 0 Z = 0 ∧
        TauCeti.homogeneousComponent H 1 Z =
          FreeLieAlgebra.of ℚ false + FreeLieAlgebra.of ℚ true := by
  intro F H Z hZ
  have h0_bot : H 0 = ⊥ := TauCeti.FreeLieAlgebra.homogeneousSubmodule_zero ℚ Bool
  have hZ0 : TauCeti.homogeneousComponent H 0 Z = 0 := by
    have hm := TauCeti.homogeneousComponent_mem H 0 Z
    rwa [h0_bot, Submodule.mem_bot] at hm
  refine ⟨hZ0, ?_⟩
  obtain ⟨c₁, c₂, hc⟩ := freeLie_deg_one_eq_smul (TauCeti.homogeneousComponent_mem H 1 Z)
  have hrat_triv : ∀ a b : ℚ, ⁅a, b⁆ = 0 := fun a b ↦ by
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
  let _ : IsLieAbelian ℚ := ⟨hrat_triv⟩
  have hlcs_rat : LieModule.lowerCentralSeries ℚ ℚ ℚ 1 = ⊥ := by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
    intro a _ b _; exact hrat_triv a b
  let _ : LieRing.IsNilpotent ℚ := (LieModule.isNilpotent_iff ℚ ℚ ℚ).mpr ⟨1, hlcs_rat⟩
  have hπ_vanish : ∀ (π : F →ₗ⁅ℚ⁆ ℚ) (u : F),
      π u = π (TauCeti.homogeneousComponent H 1 u) := fun π u ↦ by
    have hπ_higher : ∀ k ≥ 2, ∀ w ∈ H k, π w = 0 := fun k hk w hw ↦ by
      refine Submodule.span_induction (p := fun w _ ↦ π w = 0) ?_ (map_zero π)
        (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun c _ _ ha ↦ by rw [map_smul, ha, smul_zero])
        (rightNestedFreeLie_span_ge_two k hk hw)
      rintro _ ⟨bs, _, rfl⟩
      cases bs <;> dsimp only [rightNestedFreeLie] <;> rw [LieHom.map_lie] <;> exact hrat_triv _ _
    induction u using DirectSum.Decomposition.inductionOn H with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | @homogeneous k x =>
      rcases k with _ | _ | k
      · have hx0 : (x : F) = 0 := (Submodule.mem_bot ℚ).mp (h0_bot ▸ x.2)
        rw [hx0, map_zero, map_zero, map_zero]
      · rw [TauCeti.homogeneousComponent_apply_of_mem H x.2]
      · rw [TauCeti.homogeneousComponent_apply_of_mem_ne H (i := k + 2) (η := 1) x.2 (by omega),
          map_zero]
        exact hπ_higher (k + 2) (by omega) x.1 x.2
  have heval : ∀ p₁ p₂ : ℚ,
      let π : F →ₗ⁅ℚ⁆ ℚ := FreeLieAlgebra.lift ℚ (fun b ↦ cond b p₂ p₁)
      π Z = p₁ + p₂ := by
    intro p₁ p₂ π
    let Φ := liftTruncatedEnveloping (R := ℚ) hN π (map_add π)
      (fun q a ↦ by rw [map_smul, map_smul]) (fun a b ↦ LieHom.map_lie π a b)
    have hΦ_lie := liftTruncatedEnveloping_lieHom (R := ℚ) hN π (map_add π)
      (fun q a ↦ by rw [map_smul, map_smul]) (fun a b ↦ LieHom.map_lie π a b)
    have hmap := congrArg Φ hZ
    rw [hΦ_lie,
      IsNilpotent.map_log
        (TauCeti.isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom ℚ F N _ _),
      map_mul, IsNilpotent.map_exp (TauCeti.isNilpotent_truncatedEnvelopingLieHom ℚ F N _),
      IsNilpotent.map_exp (TauCeti.isNilpotent_truncatedEnvelopingLieHom ℚ F N _),
      hΦ_lie, hΦ_lie] at hmap
    have hab : TauCeti.truncatedEnvelopingLieHom ℚ ℚ 2 (p₁ + p₂) =
        IsNilpotent.log
          (IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom ℚ ℚ 2 p₁) *
            IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom ℚ ℚ 2 p₂)) := by
      have hbch := TauCeti.truncatedEnvelopingLieHom_rat_bchMul (L := ℚ) 2 p₁ p₂
      rwa [TauCeti.bchMul_of_isLieAbelian] at hbch
    have hπf : π (FreeLieAlgebra.of ℚ false) = p₁ := FreeLieAlgebra.lift_of_apply _ false
    have hπt : π (FreeLieAlgebra.of ℚ true) = p₂ := FreeLieAlgebra.lift_of_apply _ true
    rw [hπf, hπt, ← hab] at hmap
    exact TauCeti.truncatedEnvelopingLieHom_injective ℚ ℚ (by decide : 1 ≤ 2) hlcs_rat hmap
  have h10 : c₁ = 1 := by
    let π₁ : F →ₗ⁅ℚ⁆ ℚ := FreeLieAlgebra.lift ℚ (fun b ↦ cond b (0 : ℚ) 1)
    have hZ1 : π₁ Z = 1 + 0 := heval 1 0
    have hπZ : π₁ Z = c₁ := by
      rw [hπ_vanish π₁ Z, hc, map_add, map_smul, map_smul,
        show π₁ (FreeLieAlgebra.of ℚ false) = 1 from FreeLieAlgebra.lift_of_apply _ false,
        show π₁ (FreeLieAlgebra.of ℚ true) = 0 from FreeLieAlgebra.lift_of_apply _ true]
      simp
    linarith
  have h01 : c₂ = 1 := by
    let π₂ : F →ₗ⁅ℚ⁆ ℚ := FreeLieAlgebra.lift ℚ (fun b ↦ cond b (1 : ℚ) 0)
    have hZ2 : π₂ Z = 0 + 1 := heval 0 1
    have hπZ : π₂ Z = c₂ := by
      rw [hπ_vanish π₂ Z, hc, map_add, map_smul, map_smul,
        show π₂ (FreeLieAlgebra.of ℚ false) = 0 from FreeLieAlgebra.lift_of_apply _ false,
        show π₂ (FreeLieAlgebra.of ℚ true) = 1 from FreeLieAlgebra.lift_of_apply _ true]
      simp
    linarith
  rw [hc, h10, h01, one_smul, one_smul]

private theorem freeTwo_specialization_bchMul {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {s n : ℕ} (hlcs_s : LieModule.lowerCentralSeries ℝ 𝔤 𝔤 s = ⊥)
    (X_gen Y_gen : MvPolynomial (Fin n ⊕ Fin n) ℝ ⊗[ℝ] 𝔤)
    (Z_f : FreeLieAlgebra ℚ Bool)
    (hZ_f : TauCeti.truncatedEnvelopingLieHom ℚ (FreeLieAlgebra ℚ Bool) (s + 2) Z_f =
      IsNilpotent.log
        (IsNilpotent.exp
          (TauCeti.truncatedEnvelopingLieHom ℚ (FreeLieAlgebra ℚ Bool) (s + 2)
            (FreeLieAlgebra.of ℚ false)) *
          IsNilpotent.exp
            (TauCeti.truncatedEnvelopingLieHom ℚ (FreeLieAlgebra ℚ Bool) (s + 2)
              (FreeLieAlgebra.of ℚ true)))) :
    let P := MvPolynomial (Fin n ⊕ Fin n) ℝ
    let L_poly := P ⊗[ℝ] 𝔤
    let _ : LieAlgebra ℚ L_poly := TauCeti.lieAlgebraRatOfModule L_poly
    let hlcs_poly : LieModule.lowerCentralSeries P L_poly L_poly (s + 1) = ⊥ := by
      have hs0 : LieModule.lowerCentralSeries P L_poly L_poly s = ⊥ := by
        rw [LieSubmodule.lowerCentralSeries_tensor_eq_baseChange, hlcs_s,
          LieSubmodule.baseChange_bot]
      rw [LieModule.lowerCentralSeries_succ, hs0, LieSubmodule.lie_bot]
    let _ : LieRing.IsNilpotent L_poly :=
      (LieModule.isNilpotent_iff P L_poly L_poly).mpr ⟨s + 1, hlcs_poly⟩
    let φ_poly : FreeLieAlgebra ℚ Bool →ₗ⁅ℚ⁆ L_poly :=
      FreeLieAlgebra.lift ℚ (fun b ↦ cond b Y_gen X_gen)
    TauCeti.bchMul X_gen Y_gen = φ_poly Z_f := by
  intro P L_poly _ hlcs_poly _ φ_poly
  let N : ℕ := s + 2
  let FreeTwo := FreeLieAlgebra ℚ Bool
  let Ψ := liftTruncatedEnveloping (R := P) (le_refl N) φ_poly (map_add φ_poly)
    (fun q a ↦ by
      rw [show φ_poly (q • a) = q • φ_poly a from
        map_rat_smul φ_poly.toLinearMap.toAddMonoidHom q a]
      exact map_rat_smul (TauCeti.truncatedEnvelopingLieHom P L_poly N).toAddMonoidHom q (φ_poly a))
    (fun a b ↦ LieHom.map_lie φ_poly a b)
  have hΨ_lie := liftTruncatedEnveloping_lieHom (R := P) (le_refl N) φ_poly (map_add φ_poly)
    (fun q a ↦ by
      rw [show φ_poly (q • a) = q • φ_poly a from
        map_rat_smul φ_poly.toLinearMap.toAddMonoidHom q a]
      exact map_rat_smul (TauCeti.truncatedEnvelopingLieHom P L_poly N).toAddMonoidHom q (φ_poly a))
    (fun a b ↦ LieHom.map_lie φ_poly a b)
  have hmap := congrArg Ψ hZ_f
  rw [hΨ_lie,
    IsNilpotent.map_log
      (TauCeti.isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom ℚ FreeTwo N _ _),
    map_mul, IsNilpotent.map_exp (TauCeti.isNilpotent_truncatedEnvelopingLieHom ℚ FreeTwo N _),
    IsNilpotent.map_exp (TauCeti.isNilpotent_truncatedEnvelopingLieHom ℚ FreeTwo N _),
    hΨ_lie, hΨ_lie, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply] at hmap
  dsimp only [cond] at hmap
  let Θ := liftTruncatedEnveloping (R := P) (le_refl N) (id : L_poly → L_poly) (fun _ _ ↦ rfl)
    (fun q z ↦ map_rat_smul (TauCeti.truncatedEnvelopingLieHom P L_poly N).toAddMonoidHom q z)
    (fun _ _ ↦ rfl)
  have hΘ_lie := liftTruncatedEnveloping_lieHom (R := P) (le_refl N) (id : L_poly → L_poly)
    (fun _ _ ↦ rfl)
    (fun q z ↦ map_rat_smul (TauCeti.truncatedEnvelopingLieHom P L_poly N).toAddMonoidHom q z)
    (fun _ _ ↦ rfl)
  have hbch := congrArg Θ (TauCeti.truncatedEnvelopingLieHom_rat_bchMul N X_gen Y_gen)
  rw [hΘ_lie,
    IsNilpotent.map_log
      (TauCeti.isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom ℚ L_poly N _ _),
    map_mul, IsNilpotent.map_exp (TauCeti.isNilpotent_truncatedEnvelopingLieHom ℚ L_poly N _),
    IsNilpotent.map_exp (TauCeti.isNilpotent_truncatedEnvelopingLieHom ℚ L_poly N _),
    hΘ_lie, hΘ_lie] at hbch
  exact TauCeti.truncatedEnvelopingLieHom_injective P L_poly (by omega : 1 ≤ N)
    (by simpa [N] using hlcs_poly) (hbch.trans hmap.symm)

/-- In exponential coordinates of the first kind with respect to an adapted Carnot basis `B`, the
Baker--Campbell--Hausdorff group law on `TauCeti.NilpotentBCHGroup 𝔤` has the form
`(x * y)_i = x_i + y_i + Q_i(x, y)` for real two-variable polynomials
`Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ` satisfying:
1. `Q_i = 0` for `i < r` (the horizontal coordinates),
2. for `i ≥ r`, `Q_i` lies in the polynomial ideal generated by
   `{x_j y_ℓ - x_ℓ y_j | j < i, ℓ < i}`,
3. `Q_i(δ_t x, δ_t y) = t^{d_i} Q_i(x, y)` for all `x, y` and `t > 0`, and `Q_i` is
   weighted-homogeneous of degree `d_i` with respect to `Sum.elim B.d B.d`, and
4. when `d_i ≥ 2`, every variable occurring in `Q_i` has homogeneity strictly less than `d_i`. -/
theorem bch_groupLaw_structure {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {V : ℕ → Submodule ℝ 𝔤} [GradedLieAlgebra V] {s n : ℕ}
    (B : AdaptedCarnotBasis 𝔤 V s n) :
    let _ : Module ℚ 𝔤 := Module.compHom 𝔤 (algebraMap ℚ ℝ)
    let _ : LieRing.IsNilpotent 𝔤 :=
      LieAlgebra.isNilpotent_of_isCarnotStratification B.isStratification
    ∃ Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ,
      (∀ (x y : Fin n → ℝ) (i : Fin n),
        B.basis.equivFun
          (TauCeti.NilpotentBCHGroup.exp (B.basis.equivFun.symm x) *
            TauCeti.NilpotentBCHGroup.exp (B.basis.equivFun.symm y)).log i =
          x i + y i + MvPolynomial.eval (Sum.elim x y) (Q i)) ∧
      (∀ i : Fin n, i.val < B.horRank → Q i = 0) ∧
      (∀ i : Fin n, B.horRank ≤ i.val →
        Q i ∈ Ideal.span
          {p : MvPolynomial (Fin n ⊕ Fin n) ℝ | ∃ j ℓ : Fin n, j < i ∧ ℓ < i ∧
            p = MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr ℓ) -
              MvPolynomial.X (Sum.inl ℓ) * MvPolynomial.X (Sum.inr j)}) ∧
      (∀ (i : Fin n) (x y : Fin n → ℝ) {t : ℝ}, 0 < t →
        MvPolynomial.eval
          (Sum.elim (fun k ↦ t ^ B.d k * x k) (fun k ↦ t ^ B.d k * y k)) (Q i) =
          t ^ B.d i * MvPolynomial.eval (Sum.elim x y) (Q i)) ∧
      (∀ i : Fin n, MvPolynomial.IsWeightedHomogeneous (Sum.elim B.d B.d) (Q i) (B.d i)) ∧
      (∀ (i : Fin n), 2 ≤ B.d i → ∀ v ∈ MvPolynomial.vars (Q i),
        Sum.elim B.d B.d v < B.d i) := by
  have hlcs_s : LieModule.lowerCentralSeries ℝ 𝔤 𝔤 s = ⊥ :=
    B.isStratification.lowerCentralSeries_eq_bot
  let P := MvPolynomial (Fin n ⊕ Fin n) ℝ
  let L_poly := P ⊗[ℝ] 𝔤
  have hlcs_poly : LieModule.lowerCentralSeries P L_poly L_poly (s + 1) = ⊥ := by
    have hs0 : LieModule.lowerCentralSeries P L_poly L_poly s = ⊥ := by
      rw [LieSubmodule.lowerCentralSeries_tensor_eq_baseChange, hlcs_s, LieSubmodule.baseChange_bot]
    rw [LieModule.lowerCentralSeries_succ, hs0, LieSubmodule.lie_bot]
  let _ : LieAlgebra ℚ L_poly := TauCeti.lieAlgebraRatOfModule L_poly
  let _ : LieRing.IsNilpotent L_poly :=
    (LieModule.isNilpotent_iff P L_poly L_poly).mpr ⟨s + 1, hlcs_poly⟩
  let X_gen : L_poly := ∑ j : Fin n, MvPolynomial.X (Sum.inl j) ⊗ₜ[ℝ] B.basis j
  let Y_gen : L_poly := ∑ ℓ : Fin n, MvPolynomial.X (Sum.inr ℓ) ⊗ₜ[ℝ] B.basis ℓ
  let coordPoly : Fin n → L_poly →ₗ[P] P := fun i ↦
    (TensorProduct.AlgebraTensorModule.rid ℝ P P).toLinearMap.comp
      (LinearMap.baseChange P (B.basis.coord i))
  have hcoord_tmul : ∀ (i : Fin n) (p : P) (z : 𝔤),
      coordPoly i (p ⊗ₜ[ℝ] z) = p * MvPolynomial.C (B.basis.coord i z) := fun i p z ↦ by
    change TensorProduct.AlgebraTensorModule.rid ℝ P P (p ⊗ₜ[ℝ] (B.basis.coord i z)) = _
    rw [TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_comm]; rfl
  have hcoord_X : ∀ i : Fin n, coordPoly i X_gen = MvPolynomial.X (Sum.inl i) := fun i ↦ by
    simp only [X_gen, map_sum, hcoord_tmul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji)]
      simp
    · exact fun h ↦ False.elim (h (Finset.mem_univ i))
  have hcoord_Y : ∀ i : Fin n, coordPoly i Y_gen = MvPolynomial.X (Sum.inr i) := fun i ↦ by
    simp only [Y_gen, map_sum, hcoord_tmul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji)]
      simp
    · exact fun h ↦ False.elim (h (Finset.mem_univ i))
  let Z_poly : L_poly := TauCeti.bchMul X_gen Y_gen
  let Q : Fin n → P := fun i ↦
    coordPoly i Z_poly - MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)
  let N : ℕ := s + 2
  have hN2 : 2 ≤ N := by omega
  let FreeTwo := FreeLieAlgebra ℚ Bool
  let H_free := TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ Bool
  let φ_poly : FreeTwo →ₗ⁅ℚ⁆ L_poly := FreeLieAlgebra.lift ℚ (fun b ↦ cond b Y_gen X_gen)
  obtain ⟨Z_f, hZ_f⟩ := TauCeti.log_exp_mul_exp_mem_range_truncatedEnvelopingLieHom ℚ FreeTwo N
    (FreeLieAlgebra.of ℚ false) (FreeLieAlgebra.of ℚ true)
  have hZ_poly_eq : Z_poly = φ_poly Z_f :=
    freeTwo_specialization_bchMul hlcs_s X_gen Y_gen Z_f hZ_f
  have ⟨hZf0, hZf1⟩ := bchMul_freeTwo_coeff_one hN2 Z_f hZ_f
  let w_var : Fin n ⊕ Fin n → ℕ := Sum.elim B.d B.d
  let I_anti : Fin n → Ideal P := fun i ↦
    Ideal.span {p : P | ∃ j ℓ : Fin n, j < i ∧ ℓ < i ∧
      p = MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr ℓ) -
        MvPolynomial.X (Sum.inl ℓ) * MvPolynomial.X (Sum.inr j)}
  have hI_mono : ∀ {i₁ i₂ : Fin n}, i₁ ≤ i₂ → I_anti i₁ ≤ I_anti i₂ := fun {i₁ i₂} hle ↦
    Ideal.span_mono fun p ⟨j, ℓ, hj, hℓ, hp⟩ ↦
      ⟨j, ℓ, lt_of_lt_of_le hj hle, lt_of_lt_of_le hℓ hle, hp⟩
  have hcoord_mem_V : ∀ {m : ℕ} {z : 𝔤}, z ∈ V m → ∀ i : Fin n,
      B.basis.coord i z ≠ 0 → B.d i = m := by
    intro m z hz i hne
    have hdecomp : z = ∑ j : Fin n, B.basis.coord j z • B.basis j :=
      (B.basis.sum_repr z).symm
    have hproj : TauCeti.homogeneousComponent V (B.d i) z =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ B.d j = B.d i),
          B.basis.coord j z • B.basis j := by
      conv_lhs => rw [hdecomp]
      rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
      split_ifs with hjd
      · rw [TauCeti.homogeneousComponent_apply_of_mem V (hjd ▸ B.basis_mem j)]
      · rw [TauCeti.homogeneousComponent_apply_of_mem_ne V (B.basis_mem j) hjd, smul_zero]
    by_contra hdm
    have h0 : TauCeti.homogeneousComponent V (B.d i) z = 0 :=
      TauCeti.homogeneousComponent_apply_of_mem_ne V hz (Ne.symm hdm)
    rw [h0] at hproj
    have hci := congrArg (B.basis.coord i) hproj.symm
    rw [map_zero, map_sum] at hci
    rw [Finset.sum_eq_single i] at hci
    · rw [map_smul, Module.Basis.coord_apply (B.basis) i (B.basis i), Module.Basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at hci
      exact hne hci
    · intro j _ hji
      rw [map_smul, Module.Basis.coord_apply (B.basis) i (B.basis j), Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Ne.symm hji), smul_eq_mul, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))
  let AdmElem (U : L_poly) : Prop :=
    ∀ i : Fin n,
      (i.val < B.horRank → coordPoly i U = 0) ∧
      (B.horRank ≤ i.val → coordPoly i U ∈ I_anti i) ∧
      MvPolynomial.IsWeightedHomogeneous w_var (coordPoly i U) (B.d i) ∧
      (∀ v ∈ MvPolynomial.vars (coordPoly i U), w_var v < B.d i)
  have hAdm_zero : AdmElem 0 := fun i ↦ by
    simp only [map_zero, Submodule.zero_mem, MvPolynomial.isWeightedHomogeneous_zero,
      MvPolynomial.vars_0, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_self]
  have hAdm_add : ∀ {U₁ U₂ : L_poly}, AdmElem U₁ → AdmElem U₂ → AdmElem (U₁ + U₂) := by
    intro U₁ U₂ h₁ h₂ i
    rw [map_add]
    refine ⟨fun hi ↦ by rw [(h₁ i).1 hi, (h₂ i).1 hi, add_zero],
      fun hi ↦ Ideal.add_mem _ ((h₁ i).2.1 hi) ((h₂ i).2.1 hi),
      (h₁ i).2.2.1.add (h₂ i).2.2.1, fun v hv ↦ ?_⟩
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hv) with hv₁ | hv₂
    · exact (h₁ i).2.2.2 v hv₁
    · exact (h₂ i).2.2.2 v hv₂
  have hAdm_smul_rat : ∀ (q : ℚ) {U : L_poly}, AdmElem U → AdmElem (q • U) := by
    intro q U hU i
    have hlin : coordPoly i (q • U) = MvPolynomial.C (q : ℝ) * coordPoly i U := by
      have hq : q • U = (algebraMap ℚ P q) • U := by
        rw [← IsScalarTower.algebraMap_smul P q U]
      have halg : algebraMap ℚ P q = MvPolynomial.C (q : ℝ) := by
        have hhom : (algebraMap ℚ P : ℚ →+* P) =
            (MvPolynomial.C : ℝ →+* P).comp (algebraMap ℚ ℝ) := Subsingleton.elim _ _
        rw [RingHom.congr_fun hhom q, RingHom.comp_apply, eq_ratCast]
      rw [hq, map_smul, halg, smul_eq_mul]
    rw [hlin]
    refine ⟨fun hi ↦ by rw [(hU i).1 hi, mul_zero],
      fun hi ↦ Ideal.mul_mem_left _ _ ((hU i).2.1 hi),
      (hU i).2.2.1.C_mul (q : ℝ), fun v hv ↦ ?_⟩
    have hv' : v ∈ (MvPolynomial.C (q : ℝ)).vars ∪ (coordPoly i U).vars :=
      MvPolynomial.vars_mul _ _ hv
    rw [MvPolynomial.vars_C, Finset.empty_union] at hv'
    exact (hU i).2.2.2 v hv'
  have hU_expand : ∀ U : L_poly, U = ∑ j : Fin n, coordPoly j U ⊗ₜ[ℝ] B.basis j := fun U ↦ by
    refine TensorProduct.inductionOn U (fun p z ↦ ?_) (fun x y hx hy ↦ ?_)
    · conv_lhs => rw [← B.basis.sum_repr z]
      simp only [TensorProduct.tmul_sum, hcoord_tmul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]; rfl
    · simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ← hx, ← hy]
  have hvars_neg : ∀ p : P, (-p).vars = p.vars := fun p ↦ by
    have hc : ∀ d, (-p).coeff d = -p.coeff d := fun d ↦ by
      rw [show -p = (-1 : ℝ) • p from (neg_one_smul ℝ p).symm, MvPolynomial.coeff_smul,
        neg_one_smul]
    ext v; simp [MvPolynomial.mem_vars_iff_mem_support, hc]
  have hAdm_base : AdmElem ⁅X_gen, Y_gen⁆ := by
    have hbr_eq : ⁅X_gen, Y_gen⁆ = ∑ j : Fin n, ∑ ℓ ∈ Finset.univ.filter (· > j),
        (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr ℓ) -
          MvPolynomial.X (Sum.inl ℓ) * MvPolynomial.X (Sum.inr j)) ⊗ₜ[ℝ]
          ⁅B.basis j, B.basis ℓ⁆ := by
      dsimp only [X_gen, Y_gen]
      simp only [sum_lie, lie_sum]
      rw [Finset.sum_comm]
      have hdiag : ∀ j : Fin n,
          ⁅(MvPolynomial.X (Sum.inl j) : P) ⊗ₜ[ℝ] B.basis j,
            (MvPolynomial.X (Sum.inr j) : P) ⊗ₜ[ℝ] B.basis j⁆ = 0 := fun j ↦ by
        rw [LieAlgebra.ExtendScalars.bracket_tmul, lie_self, TensorProduct.tmul_zero]
      have hsplit : ∀ j : Fin n,
          ∑ ℓ : Fin n, ⁅(MvPolynomial.X (Sum.inl j) : P) ⊗ₜ[ℝ] B.basis j,
            (MvPolynomial.X (Sum.inr ℓ) : P) ⊗ₜ[ℝ] B.basis ℓ⁆ =
          (∑ ℓ ∈ Finset.univ.filter (· > j),
            (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr ℓ) : P) ⊗ₜ[ℝ]
              ⁅B.basis j, B.basis ℓ⁆) +
          (∑ ℓ ∈ Finset.univ.filter (· < j),
            (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr ℓ) : P) ⊗ₜ[ℝ]
              ⁅B.basis j, B.basis ℓ⁆) := fun j ↦ by
        have h1 : ∑ ℓ : Fin n, ⁅(MvPolynomial.X (Sum.inl j) : P) ⊗ₜ[ℝ] B.basis j,
            (MvPolynomial.X (Sum.inr ℓ) : P) ⊗ₜ[ℝ] B.basis ℓ⁆ =
            ∑ ℓ ∈ (Finset.univ.filter (· > j) ∪ Finset.univ.filter (· < j)),
              ⁅(MvPolynomial.X (Sum.inl j) : P) ⊗ₜ[ℝ] B.basis j,
                (MvPolynomial.X (Sum.inr ℓ) : P) ⊗ₜ[ℝ] B.basis ℓ⁆ := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hnot ↦ ?_
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
          have hjeq : ℓ = j := le_antisymm (le_of_not_gt hnot.1) (le_of_not_gt hnot.2)
          subst hjeq; exact hdiag ℓ
        rw [h1, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
        have hterm_eq : ∀ {S : Finset (Fin n)},
            (∑ ℓ ∈ S, ⁅(MvPolynomial.X (Sum.inl j) : P) ⊗ₜ[ℝ] B.basis j,
              (MvPolynomial.X (Sum.inr ℓ) : P) ⊗ₜ[ℝ] B.basis ℓ⁆) =
            ∑ ℓ ∈ S, (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr ℓ) : P) ⊗ₜ[ℝ]
              ⁅B.basis j, B.basis ℓ⁆ := fun {S} ↦
          Finset.sum_congr rfl fun ℓ _ ↦ by
            simp [LieAlgebra.ExtendScalars.bracket_tmul]
        rw [hterm_eq, hterm_eq]
      rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib]
      have hswap : (∑ x : Fin n, ∑ ℓ ∈ Finset.univ.filter (· < x),
          (MvPolynomial.X (Sum.inl x) * MvPolynomial.X (Sum.inr ℓ) : P) ⊗ₜ[ℝ]
            ⁅B.basis x, B.basis ℓ⁆) =
          ∑ j : Fin n, ∑ ℓ ∈ Finset.univ.filter (· > j),
            (-(MvPolynomial.X (Sum.inl ℓ) * MvPolynomial.X (Sum.inr j) : P)) ⊗ₜ[ℝ]
              ⁅B.basis j, B.basis ℓ⁆ := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨x, ℓ⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
        · rintro ⟨x₁, ℓ₁⟩ _ ⟨x₂, ℓ₂⟩ _ h
          simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, h2⟩
          obtain rfl : x₁ = x₂ := eq_of_heq h2
          rfl
        · rintro ⟨j, ℓ⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨⟨ℓ, j⟩, by simp [hp], rfl⟩
        · rintro ⟨x, ℓ⟩ _
          dsimp only
          rw [← lie_skew (B.basis ℓ) (B.basis x), TensorProduct.tmul_neg, TensorProduct.neg_tmul,
            neg_neg]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← TensorProduct.add_tmul, sub_eq_add_neg]
    intro i
    rw [hbr_eq]
    simp only [map_sum, hcoord_tmul]
    have hterm : ∀ (j ℓ : Fin n), j < ℓ →
        let pij : P := (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr ℓ) -
          MvPolynomial.X (Sum.inl ℓ) * MvPolynomial.X (Sum.inr j)) *
          MvPolynomial.C (B.basis.coord i ⁅B.basis j, B.basis ℓ⁆)
        (i.val < B.horRank → pij = 0) ∧
        (B.horRank ≤ i.val → pij ∈ I_anti i) ∧
        MvPolynomial.IsWeightedHomogeneous w_var pij (B.d i) ∧
        (∀ v ∈ MvPolynomial.vars pij, w_var v < B.d i) := by
      intro j ℓ _ pij
      have hbr_mem : ⁅B.basis j, B.basis ℓ⁆ ∈ V (B.d j + B.d ℓ) :=
        SetLike.GradedBracket.bracket_mem (B.basis_mem j) (B.basis_mem ℓ)
      by_cases hc0 : B.basis.coord i ⁅B.basis j, B.basis ℓ⁆ = 0
      · have hp0 : pij = 0 := by simp [pij, hc0]
        rw [hp0]
        exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _,
          MvPolynomial.isWeightedHomogeneous_zero _ _ _, by simp⟩
      · have hdi : B.d i = B.d j + B.d ℓ := hcoord_mem_V hbr_mem i hc0
        have hdj1 := B.one_le_d j
        have hdℓ1 := B.one_le_d ℓ
        have hdj_lt : B.d j < B.d i := by omega
        have hdℓ_lt : B.d ℓ < B.d i := by omega
        have hj_lt_i : j < i := by
          by_contra hge
          have := B.d_mono (Fin.le_def.mpr (Nat.le_of_not_lt hge))
          omega
        have hℓ_lt_i : ℓ < i := by
          by_contra hge
          have := B.d_mono (Fin.le_def.mpr (Nat.le_of_not_lt hge))
          omega
        have hwh1 : MvPolynomial.IsWeightedHomogeneous w_var
            (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr ℓ) : P) (B.d i) := by
          rw [hdi]
          exact (MvPolynomial.isWeightedHomogeneous_X ℝ w_var (Sum.inl j)).mul
            (MvPolynomial.isWeightedHomogeneous_X ℝ w_var (Sum.inr ℓ))
        have hwh2 : MvPolynomial.IsWeightedHomogeneous w_var
            (MvPolynomial.X (Sum.inl ℓ) * MvPolynomial.X (Sum.inr j) : P) (B.d i) := by
          rw [hdi, Nat.add_comm]
          exact (MvPolynomial.isWeightedHomogeneous_X ℝ w_var (Sum.inl ℓ)).mul
            (MvPolynomial.isWeightedHomogeneous_X ℝ w_var (Sum.inr j))
        have hwh : MvPolynomial.IsWeightedHomogeneous w_var pij (B.d i) := by
          dsimp only [pij]; rw [mul_comm]
          exact (hwh1.sub hwh2).C_mul _
        refine ⟨fun hi_lt ↦ ?_, fun _ ↦ ?_, hwh, fun v hv ↦ ?_⟩
        · have hd1 := (B.val_lt_horRank_iff i).mp hi_lt
          omega
        · dsimp only [pij]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, ℓ, hj_lt_i, hℓ_lt_i, rfl⟩)
        · dsimp only [pij] at hv
          have hv1 := MvPolynomial.vars_mul _ _ hv
          rw [MvPolynomial.vars_C, Finset.union_empty, sub_eq_add_neg] at hv1
          rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hv1) with hva | hvb
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hva) with hvx | hvy
            · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvx; subst hvx; exact hdj_lt
            · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvy; subst hvy; exact hdℓ_lt
          · rw [hvars_neg] at hvb
            rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hvb) with hvx | hvy
            · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvx; subst hvx; exact hdℓ_lt
            · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvy; subst hvy; exact hdj_lt
    refine ⟨fun hi ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun ℓ hℓ ↦
        (hterm j ℓ (Finset.mem_filter.mp hℓ).2).1 hi,
      fun hi ↦ sum_mem fun j _ ↦ sum_mem fun ℓ hℓ ↦
        (hterm j ℓ (Finset.mem_filter.mp hℓ).2).2.1 hi,
      MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j _ ↦
        MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun ℓ hℓ ↦
          (hterm j ℓ (Finset.mem_filter.mp hℓ).2).2.2.1,
      fun v hv ↦ ?_⟩
    obtain ⟨j, _, hjv⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hv)
    obtain ⟨ℓ, hℓ, hℓv⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hjv)
    exact (hterm j ℓ (Finset.mem_filter.mp hℓ).2).2.2.2 v hℓv
  have hAdm_step : ∀ (b : Bool) {U : L_poly}, AdmElem U →
      AdmElem ⁅cond b Y_gen X_gen, U⁆ := by
    intro b U hU i
    let varOf : Fin n → Fin n ⊕ Fin n := fun k ↦ cond b (Sum.inr k) (Sum.inl k)
    have hw_varOf : ∀ k : Fin n, w_var (varOf k) = B.d k := fun k ↦ by cases b <;> rfl
    have hgen_eq : cond b Y_gen X_gen = ∑ k : Fin n, MvPolynomial.X (varOf k) ⊗ₜ[ℝ] B.basis k := by
      cases b <;> rfl
    have hcoord_br : coordPoly i ⁅cond b Y_gen X_gen, U⁆ =
        ∑ k : Fin n, ∑ m : Fin n,
          (MvPolynomial.X (varOf k) * coordPoly m U) *
            MvPolynomial.C (B.basis.coord i ⁅B.basis k, B.basis m⁆) := by
      conv_lhs => rw [hgen_eq, hU_expand U]
      simp only [sum_lie, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [lie_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [LieAlgebra.ExtendScalars.bracket_tmul, hcoord_tmul]
    rw [hcoord_br]
    have hterm : ∀ (k m : Fin n),
        let pkm : P := (MvPolynomial.X (varOf k) * coordPoly m U) *
          MvPolynomial.C (B.basis.coord i ⁅B.basis k, B.basis m⁆)
        (i.val < B.horRank → pkm = 0) ∧
        (B.horRank ≤ i.val → pkm ∈ I_anti i) ∧
        MvPolynomial.IsWeightedHomogeneous w_var pkm (B.d i) ∧
        (∀ v ∈ MvPolynomial.vars pkm, w_var v < B.d i) := by
      intro k m pkm
      have hbr_mem : ⁅B.basis k, B.basis m⁆ ∈ V (B.d k + B.d m) :=
        SetLike.GradedBracket.bracket_mem (B.basis_mem k) (B.basis_mem m)
      by_cases hc0 : B.basis.coord i ⁅B.basis k, B.basis m⁆ = 0
      · have hp0 : pkm = 0 := by simp [pkm, hc0]
        rw [hp0]
        exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _,
          MvPolynomial.isWeightedHomogeneous_zero _ _ _, by simp⟩
      · have hdi : B.d i = B.d k + B.d m := hcoord_mem_V hbr_mem i hc0
        have hdk1 := B.one_le_d k
        have hdm1 := B.one_le_d m
        by_cases hm_lt : m.val < B.horRank
        · have hcm0 : coordPoly m U = 0 := (hU m).1 hm_lt
          have hp0 : pkm = 0 := by simp [pkm, hcm0]
          rw [hp0]
          exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _,
            MvPolynomial.isWeightedHomogeneous_zero _ _ _, by simp⟩
        · have hm_ge : B.horRank ≤ m.val := Nat.le_of_not_lt hm_lt
          have hdm_lt : B.d m < B.d i := by omega
          have hdk_lt : B.d k < B.d i := by omega
          have hm_le_i : m ≤ i := by
            by_contra hgt
            have := B.d_mono (Fin.le_def.mpr (Nat.le_of_lt (lt_of_not_ge hgt)))
            omega
          have hwh_X : MvPolynomial.IsWeightedHomogeneous w_var
              (MvPolynomial.X (varOf k) : P) (B.d k) := by
            rw [← hw_varOf k]
            exact MvPolynomial.isWeightedHomogeneous_X ℝ w_var (varOf k)
          have hwh : MvPolynomial.IsWeightedHomogeneous w_var pkm (B.d i) := by
            dsimp only [pkm]
            rw [mul_comm, hdi]
            exact (hwh_X.mul (hU m).2.2.1).C_mul _
          refine ⟨fun hi_lt ↦ ?_, fun _ ↦ ?_, hwh, fun v hv ↦ ?_⟩
          · have hd1 := (B.val_lt_horRank_iff i).mp hi_lt
            omega
          · dsimp only [pkm]
            have hm_in : coordPoly m U ∈ I_anti i := hI_mono hm_le_i ((hU m).2.1 hm_ge)
            exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hm_in)
          · dsimp only [pkm] at hv
            have hv1 := MvPolynomial.vars_mul _ _ hv
            rw [MvPolynomial.vars_C, Finset.union_empty] at hv1
            rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv1) with hvx | hvy
            · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvx
              subst hvx; rw [hw_varOf]; exact hdk_lt
            · exact ((hU m).2.2.2 v hvy).trans hdm_lt
    refine ⟨fun hi ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun m _ ↦ (hterm k m).1 hi,
      fun hi ↦ sum_mem fun k _ ↦ sum_mem fun m _ ↦ (hterm k m).2.1 hi,
      MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun k _ ↦
        MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun m _ ↦ (hterm k m).2.2.1,
      fun v hv ↦ ?_⟩
    obtain ⟨k, _, hkv⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hv)
    obtain ⟨m, _, hmv⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hkv)
    exact (hterm k m).2.2.2 v hmv
  have hAdm_rightNested : ∀ bs : List Bool, AdmElem (φ_poly (rightNestedFreeLie bs)) := by
    intro bs
    induction bs with
    | nil =>
      dsimp only [rightNestedFreeLie]
      rw [LieHom.map_lie, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
      exact hAdm_base
    | cons b bs ih =>
      dsimp only [rightNestedFreeLie]
      rw [LieHom.map_lie, FreeLieAlgebra.lift_of_apply]
      exact hAdm_step b ih
  have hAdm_homog : ∀ {m : ℕ}, 2 ≤ m → ∀ w ∈ H_free m, AdmElem (φ_poly w) := by
    intro m hm w hw
    refine Submodule.span_induction (p := fun w _ ↦ AdmElem (φ_poly w))
      (by rintro _ ⟨bs, _, rfl⟩; exact hAdm_rightNested bs)
      (by rw [map_zero]; exact hAdm_zero)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact hAdm_add ha hb)
      (fun q a _ ha ↦ by
        rw [show φ_poly (q • a) = q • φ_poly a from
          map_rat_smul φ_poly.toLinearMap.toAddMonoidHom q a]
        exact hAdm_smul_rat q ha)
      (rightNestedFreeLie_span_ge_two m hm hw)
  let Z_rem : FreeTwo := Z_f - TauCeti.homogeneousComponent H_free 0 Z_f -
    TauCeti.homogeneousComponent H_free 1 Z_f
  have hAdm_Zrem : AdmElem (φ_poly Z_rem) := by
    have hdecomp_rem : ∀ w : FreeTwo,
        AdmElem (φ_poly (w - TauCeti.homogeneousComponent H_free 0 w -
          TauCeti.homogeneousComponent H_free 1 w)) := by
      intro w
      induction w using DirectSum.Decomposition.inductionOn H_free with
      | zero =>
        simp only [map_zero, sub_zero]
        exact hAdm_zero
      | add a b ha hb =>
        have hrew : a + b - TauCeti.homogeneousComponent H_free 0 (a + b) -
            TauCeti.homogeneousComponent H_free 1 (a + b) =
          (a - TauCeti.homogeneousComponent H_free 0 a -
            TauCeti.homogeneousComponent H_free 1 a) +
          (b - TauCeti.homogeneousComponent H_free 0 b -
            TauCeti.homogeneousComponent H_free 1 b) := by simp only [map_add]; abel
        rw [hrew, map_add]; exact hAdm_add ha hb
      | @homogeneous m x =>
        rcases m with _ | _ | m
        · rw [TauCeti.homogeneousComponent_apply_of_mem H_free x.2, sub_self, zero_sub,
            TauCeti.homogeneousComponent_apply_of_mem_ne H_free (i := 0) (η := 1) x.2 (by decide),
            neg_zero, map_zero]
          exact hAdm_zero
        · rw [TauCeti.homogeneousComponent_apply_of_mem_ne H_free (i := 1) (η := 0) x.2 (by decide),
            sub_zero, TauCeti.homogeneousComponent_apply_of_mem H_free x.2, sub_self, map_zero]
          exact hAdm_zero
        · rw [TauCeti.homogeneousComponent_apply_of_mem_ne H_free (i := m + 2) (η := 0) x.2
              (by omega),
            TauCeti.homogeneousComponent_apply_of_mem_ne H_free (i := m + 2) (η := 1) x.2
              (by omega),
            sub_zero, sub_zero]
          exact hAdm_homog (by omega) x.1 x.2
    exact hdecomp_rem Z_f
  have hQ_eq : ∀ i : Fin n, Q i = coordPoly i (φ_poly Z_rem) := fun i ↦ by
    dsimp only [Q, Z_rem]
    rw [hZ_poly_eq, hZf0, sub_zero, hZf1, map_sub, map_add,
      FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
    dsimp only [cond]
    rw [map_sub, map_add, hcoord_X, hcoord_Y]
    abel
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let _ : Module ℚ 𝔤 := Module.compHom 𝔤 (algebraMap ℚ ℝ)
    let _ : LieAlgebra ℚ 𝔤 := TauCeti.lieAlgebraRatOfModule 𝔤
    let _ : LieRing.IsNilpotent 𝔤 :=
      LieAlgebra.isNilpotent_of_isCarnotStratification B.isStratification
    intro x y i
    let evAlg : P →ₐ[ℝ] ℝ := MvPolynomial.aeval (Sum.elim x y)
    let evLin : L_poly →ₗ[ℝ] 𝔤 :=
      (TensorProduct.lid ℝ 𝔤).toLinearMap.comp (TensorProduct.map evAlg.toLinearMap LinearMap.id)
    let evLie : L_poly →ₗ⁅ℝ⁆ 𝔤 :=
      { evLin with
        map_lie' := fun {u v} ↦ by
          change evLin ⁅u, v⁆ = ⁅evLin u, evLin v⁆
          refine TensorProduct.inductionOn u (fun p₁ z₁ ↦ ?_)
            (fun a b ha hb ↦ by rw [add_lie, map_add, map_add, add_lie, ha, hb])
          refine TensorProduct.inductionOn v (fun p₂ z₂ ↦ ?_)
            (fun a b ha hb ↦ by rw [lie_add, map_add, map_add, lie_add, ha, hb])
          change evAlg (p₁ * p₂) • ⁅z₁, z₂⁆ = ⁅evAlg p₁ • z₁, evAlg p₂ • z₂⁆
          rw [map_mul, smul_lie, lie_smul, mul_smul] }
    have hev_tmul : ∀ (p : P) (z : 𝔤), evLie (p ⊗ₜ[ℝ] z) = MvPolynomial.eval (Sum.elim x y) p • z :=
      fun _ _ ↦ rfl
    have hev_X : evLie X_gen = B.basis.equivFun.symm x := by
      simp only [X_gen, map_sum, hev_tmul, MvPolynomial.eval_X, Sum.elim_inl]
      exact (B.basis.equivFun_symm_apply x).symm
    have hev_Y : evLie Y_gen = B.basis.equivFun.symm y := by
      simp only [Y_gen, map_sum, hev_tmul, MvPolynomial.eval_X, Sum.elim_inr]
      exact (B.basis.equivFun_symm_apply y).symm
    have hev_Z : evLie Z_poly =
        TauCeti.bchMul (B.basis.equivFun.symm x) (B.basis.equivFun.symm y) := by
      dsimp only [Z_poly]
      rw [TauCeti.map_bchMul evLie, hev_X, hev_Y]
    have hcoord_ev : ∀ U : L_poly,
        B.basis.equivFun (evLie U) i = MvPolynomial.eval (Sum.elim x y) (coordPoly i U) := by
      intro U
      refine TensorProduct.inductionOn U (fun p z ↦ ?_)
        (fun a b ha hb ↦ by rw [map_add, map_add, Pi.add_apply, map_add, map_add, ha, hb])
      rw [hev_tmul, hcoord_tmul, map_smul, MvPolynomial.eval_mul, MvPolynomial.eval_C]
      rfl
    rw [TauCeti.NilpotentBCHGroup.log_mul, TauCeti.NilpotentBCHGroup.log_exp,
      TauCeti.NilpotentBCHGroup.log_exp, ← hev_Z, hcoord_ev]
    dsimp only [Q]
    rw [map_sub, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
    ring
  · intro i hi
    rw [hQ_eq i]; exact (hAdm_Zrem i).1 hi
  · intro i hi
    rw [hQ_eq i]; exact (hAdm_Zrem i).2.1 hi
  · intro i x y t _
    have hwh : MvPolynomial.IsWeightedHomogeneous w_var (Q i) (B.d i) := by
      rw [hQ_eq i]; exact (hAdm_Zrem i).2.2.1
    rw [MvPolynomial.as_sum (Q i), map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hwm : Finsupp.weight w_var m = B.d i := hwh (MvPolynomial.mem_support_iff.mp hm)
    simp only [MvPolynomial.eval_monomial, Finsupp.prod]
    have hprod : (∏ v ∈ m.support,
        Sum.elim (fun k ↦ t ^ B.d k * x k) (fun k ↦ t ^ B.d k * y k) v ^ m v) =
        t ^ Finsupp.weight w_var m * ∏ v ∈ m.support, Sum.elim x y v ^ m v := by
      have hfactor : ∀ v ∈ m.support,
          Sum.elim (fun k ↦ t ^ B.d k * x k) (fun k ↦ t ^ B.d k * y k) v ^ m v =
            t ^ (m v * w_var v) * Sum.elim x y v ^ m v := fun v _ ↦ by
        cases v with
        | inl k => simp [w_var, mul_pow, ← pow_mul, mul_comm (B.d k)]
        | inr k => simp [w_var, mul_pow, ← pow_mul, mul_comm (B.d k)]
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [hprod, hwm]; ring
  · intro i
    rw [hQ_eq i]; exact (hAdm_Zrem i).2.2.1
  · intro i _ v hv
    rw [hQ_eq i] at hv; exact (hAdm_Zrem i).2.2.2 v hv

end BCHPolynomialStructure

end Papers.arxiv_2505_14678
