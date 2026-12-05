module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobi David Olabiyi, "Multiplication
   Operator Semigroups on Banach lattice valued continuous function spaces", arXiv:2510.03607,
   https://arxiv.org/abs/2510.03607. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.Centre
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Core Definitions: SOT Centre, Bounded Continuous Central Maps, and Multiplication Operators

This module introduces the foundational spaces and operators for the formalization of
Olabiyi (2025), *Multiplication Operator Semigroups on Banach lattice valued continuous function
spaces* (`arXiv:2510.03607`):

1. **`CentreSOT E`**: the centre $\mathcal{Z}(E)$ equipped with the strong operator topology
   (induced from `E →Lₚₜ[ℂ] E`), together with Banach–Steinhaus uniform boundedness on compact sets
   and SOT-continuity of pointwise operator evaluation and pointwise exponentials.
2. **`CbCentreSOT Ω E`**: the space $C_b(\Omega, \mathcal{Z}(E)_{\mathbf{s}})$ of norm-bounded
   SOT-continuous maps $\Omega \to \mathcal{Z}(E)_{\mathbf{s}}$, endowed with its supremum operator
   norm making it a commutative normed `ℂ`-algebra.
3. **`multOp` (`defn:mop1`)**: the multiplication operator $(\mathcal{M}_\phi, D(\mathcal{M}_\phi))$
   on $C_0(\Omega, E)$ induced by a continuous $\phi : \Omega \to \mathcal{Z}(E)_{\mathbf{s}}$,
   and the bounded multiplication operator `multOpCLM` for
   $\phi \in C_b(\Omega, \mathcal{Z}(E)_{\mathbf{s}})$.
4. **`pointwiseExpCb` and `multSemigroupOp` (`defn:msg1`)**: the pointwise exponential family
   $x \mapsto e^{t\phi(x)}$ in $C_b(\Omega, \mathcal{Z}(E)_{\mathbf{s}})$ under the boundedness
   hypothesis $\sup_{x \in \Omega} \|e^{t_0\phi(x)}\|_{\mathscr{L}(E)} < \infty$ for some
   $t_0 \in (0, 1]$, and the induced multiplication operator family $\mathcal{T}_\phi(t)$.

## Main declarations

- `Papers.arxiv_2510_03607.CentreSOT`
- `Papers.arxiv_2510_03607.CbCentreSOT`
- `Papers.arxiv_2510_03607.multOpDomain`, `Papers.arxiv_2510_03607.multOp`,
  `Papers.arxiv_2510_03607.multOpCLM`
- `Papers.arxiv_2510_03607.pointwiseExp`, `Papers.arxiv_2510_03607.pointwiseExpCb`,
  `Papers.arxiv_2510_03607.multSemigroupOp`

## Source correspondence

- `main.tex`:
  - Section 1 (`main.tex:195-198`): `CentreSOT` ($\mathcal{Z}(E)_{\mathbf{s}}$).
  - Section 2 (`main.tex:234-242`): `CbCentreSOT` ($C_b(\Omega, \mathcal{Z}(E)_{\mathbf{s}})$).
  - Definition `\ref{defn:mop1}` (`main.tex:246-253`): `multOpDomain`, `multOp`.
  - Definition `\ref{defn:msg1}` (`main.tex:363-367`): `pointwiseExp`, `pointwiseExpCb`,
    `multSemigroupOp`.

## Formalization Notes

None in the definitions themselves.
-/

public section

noncomputable section

open ComplexBanachLattice Filter Set Topology
open scoped BoundedContinuousFunction NNReal ZeroAtInfty

universe u v

namespace Papers.arxiv_2510_03607

/-! ### The Centre with the Strong Operator Topology (`CentreSOT`) -/

/-- The centre $\mathcal{Z}(E)$ of a complex Banach lattice `E`, equipped with the strong operator
topology (the topology of pointwise convergence on `E`). -/
structure CentreSOT (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ComplexBanachLattice E] where
  /-- The underlying element of the centre `Centre E`. -/
  toCentre : Centre E

namespace CentreSOT

section Basic

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- Embed `CentreSOT E` into `E →Lₚₜ[ℂ] E` (`PointwiseConvergenceCLM`). -/
@[expose]
def toPointwise (T : CentreSOT E) : E →Lₚₜ[ℂ] E :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) E E (T.toCentre : E →L[ℂ] E)

lemma toPointwise_def (T : CentreSOT E) :
    T.toPointwise = ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) E E
      (T.toCentre : E →L[ℂ] E) := rfl

lemma toPointwise_injective : Function.Injective (toPointwise (E := E)) := by
  intro S T h
  cases S with | mk S => cases T with | mk T =>
  congr 1
  exact Subtype.ext (ContinuousLinearMap.toPointwiseConvergenceCLM_injective h)

/-- Wrap an element of `Centre E` as an element of `CentreSOT E`. -/
@[expose]
def ofCentre (T : Centre E) : CentreSOT E := ⟨T⟩

lemma ofCentre_def (T : Centre E) : ofCentre T = ⟨T⟩ := rfl

@[simp]
theorem toCentre_ofCentre (T : Centre E) : (ofCentre T).toCentre = T := rfl

@[simp]
theorem ofCentre_toCentre (T : CentreSOT E) : ofCentre T.toCentre = T := by
  cases T; rfl

@[ext]
theorem ext {S T : CentreSOT E} (h : S.toCentre = T.toCentre) : S = T := by
  cases S; cases T; congr

/-- Strong operator topology on `CentreSOT E`, induced from `E →Lₚₜ[ℂ] E`. -/
instance instTopologicalSpace : TopologicalSpace (CentreSOT E) :=
  TopologicalSpace.induced (toPointwise (E := E)) inferInstance

instance instT2Space : T2Space (CentreSOT E) :=
  Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, toPointwise_injective⟩

/-- Equivalence between `CentreSOT E` and `Centre E`. -/
@[expose]
def equivCentre : CentreSOT E ≃ Centre E where
  toFun := toCentre
  invFun := ofCentre
  left_inv := ofCentre_toCentre
  right_inv := toCentre_ofCentre

instance instZero : Zero (CentreSOT E) := ⟨ofCentre 0⟩
instance instOne : One (CentreSOT E) := ⟨ofCentre 1⟩
instance instAdd : Add (CentreSOT E) := ⟨fun S T ↦ ofCentre (S.toCentre + T.toCentre)⟩
instance instNeg : Neg (CentreSOT E) := ⟨fun T ↦ ofCentre (-T.toCentre)⟩
instance instSub : Sub (CentreSOT E) := ⟨fun S T ↦ ofCentre (S.toCentre - T.toCentre)⟩
instance instMul : Mul (CentreSOT E) := ⟨fun S T ↦ ofCentre (S.toCentre * T.toCentre)⟩
instance instSMulComplex : SMul ℂ (CentreSOT E) := ⟨fun c T ↦ ofCentre (c • T.toCentre)⟩
instance instSMulReal : SMul ℝ (CentreSOT E) := ⟨fun r T ↦ ofCentre (r • T.toCentre)⟩

@[simp] theorem toCentre_zero : (0 : CentreSOT E).toCentre = 0 := rfl
@[simp] theorem toCentre_one : (1 : CentreSOT E).toCentre = 1 := rfl
@[simp] theorem toCentre_add (S T : CentreSOT E) :
    (S + T).toCentre = S.toCentre + T.toCentre := rfl
@[simp] theorem toCentre_neg (T : CentreSOT E) : (-T).toCentre = -T.toCentre := rfl
@[simp] theorem toCentre_sub (S T : CentreSOT E) :
    (S - T).toCentre = S.toCentre - T.toCentre := rfl
@[simp] theorem toCentre_mul (S T : CentreSOT E) :
    (S * T).toCentre = S.toCentre * T.toCentre := rfl
@[simp] theorem toCentre_smul_complex (c : ℂ) (T : CentreSOT E) :
    (c • T).toCentre = c • T.toCentre := rfl
@[simp] theorem toCentre_smul_real (r : ℝ) (T : CentreSOT E) :
    (r • T).toCentre = r • T.toCentre := rfl

instance instCommRing : CommRing (CentreSOT E) where
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)
  mul_assoc a b c := ext (mul_assoc _ _ _)
  one_mul a := ext (one_mul _)
  mul_one a := ext (mul_one _)
  zero_mul a := ext (zero_mul _)
  mul_zero a := ext (mul_zero _)
  left_distrib a b c := ext (left_distrib _ _ _)
  right_distrib a b c := ext (right_distrib _ _ _)
  mul_comm a b := ext (mul_comm _ _)

instance instAlgebraComplex : Algebra ℂ (CentreSOT E) where
  algebraMap :=
    { toFun c := ofCentre (algebraMap ℂ (Centre E) c)
      map_one' := ext (map_one _)
      map_mul' _ _ := ext (map_mul _ _ _)
      map_zero' := ext (map_zero _)
      map_add' _ _ := ext (map_add _ _ _) }
  commutes' _ _ := mul_comm _ _
  smul_def' r T := ext (Algebra.smul_def r T.toCentre)

@[simp]
theorem toCentre_algebraMap (c : ℂ) :
    (algebraMap ℂ (CentreSOT E) c).toCentre = algebraMap ℂ (Centre E) c := rfl

/-- Continuity into `CentreSOT E` is equivalent to pointwise continuity of evaluation on `E`. -/
theorem continuous_iff {α : Type*} [TopologicalSpace α] {φ : α → CentreSOT E} :
    Continuous φ ↔ ∀ z : E, Continuous fun x ↦ ((φ x).toCentre : E →L[ℂ] E) z := by
  rw [continuous_induced_rng]
  refine ⟨fun h z ↦ (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) E z).continuous.comp h,
    fun h ↦ PointwiseConvergenceCLM.continuous_of_continuous_eval h⟩

/-- Convergence in `CentreSOT E` is equivalent to pointwise convergence on every `z : E`. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {φ : ι → CentreSOT E} {T : CentreSOT E} :
    Tendsto φ l (𝓝 T) ↔
      ∀ z : E, Tendsto (fun i ↦ ((φ i).toCentre : E →L[ℂ] E) z) l
        (𝓝 ((T.toCentre : E →L[ℂ] E) z)) := by
  have himb : Topology.IsInducing (toPointwise (E := E)) := ⟨rfl⟩
  rw [himb.tendsto_nhds_iff, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  rfl

/-- Evaluation at a fixed vector `z : E` preserves continuity of `CentreSOT E`-valued maps. -/
theorem continuous_apply {α : Type*} [TopologicalSpace α] {φ : α → CentreSOT E}
    (hφ : Continuous φ) (z : E) : Continuous fun x ↦ ((φ x).toCentre : E →L[ℂ] E) z :=
  continuous_iff.mp hφ z

/-- Addition in `CentreSOT E` is jointly continuous. -/
instance instContinuousAdd : ContinuousAdd (CentreSOT E) where
  continuous_add := continuous_iff.mpr fun z ↦
    ((continuous_apply continuous_fst z).add (continuous_apply continuous_snd z))

/-- Negation in `CentreSOT E` is continuous. -/
instance instContinuousNeg : ContinuousNeg (CentreSOT E) where
  continuous_neg := continuous_iff.mpr fun z ↦ (continuous_apply continuous_id z).neg

/-- Subtraction in `CentreSOT E` is jointly continuous. -/
instance instContinuousSub : ContinuousSub (CentreSOT E) where
  continuous_sub := continuous_iff.mpr fun z ↦
    ((continuous_apply continuous_fst z).sub (continuous_apply continuous_snd z))

/-- Complex scalar multiplication into `CentreSOT E` is continuous in both variables. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (CentreSOT E) where
  continuous_smul := continuous_iff.mpr fun z ↦
    continuous_fst.smul (continuous_apply continuous_snd z)

/-- Real scalar multiplication into `CentreSOT E` is continuous in both variables. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (CentreSOT E) where
  continuous_smul := continuous_iff.mpr fun z ↦
    continuous_fst.smul (continuous_apply continuous_snd z)

/-- By the Banach–Steinhaus uniform boundedness principle, any SOT-continuous family is uniformly
norm-bounded on every compact subset `K ⊆ α`. -/
theorem bddAbove_norm_image_of_isCompact {α : Type*} [TopologicalSpace α] {φ : α → CentreSOT E}
    (hφ : Continuous φ) {K : Set α} (hK : IsCompact K) :
    BddAbove (Set.range fun x : K ↦ ‖((φ x).toCentre : E →L[ℂ] E)‖) := by
  let : CompleteSpace E := ComplexBanachLattice.completeSpace E
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : K → E →L[ℂ] E := fun x ↦ ((φ x).toCentre : E →L[ℂ] E)
  have hg : ∀ z : E, ∃ C : ℝ, ∀ x : K, ‖g x z‖ ≤ C := fun z ↦ by
    have hcont : Continuous fun x : K ↦ ‖g x z‖ :=
      ((continuous_apply hφ z).comp continuous_subtype_val).norm
    obtain ⟨C, hC⟩ := (isCompact_range hcont).bddAbove
    exact ⟨C, fun x ↦ hC (Set.mem_range_self x)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hg
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

/-- Quantitative uniform norm bound for an SOT-continuous family on a compact set `K`. -/
theorem exists_norm_le_on_of_isCompact {α : Type*} [TopologicalSpace α] {φ : α → CentreSOT E}
    (hφ : Continuous φ) {K : Set α} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖((φ x).toCentre : E →L[ℂ] E)‖ ≤ C := by
  obtain ⟨C, hC⟩ := bddAbove_norm_image_of_isCompact hφ hK
  refine ⟨max C 0, le_max_right C 0, fun x hx ↦ ?_⟩
  exact (hC (Set.mem_range_self (⟨x, hx⟩ : K))).trans (le_max_left C 0)

/-- On a locally compact space `Ω`, pairing a continuous `φ : C(Ω, CentreSOT E)` with a
continuous `s : C(Ω, E)` yields a continuous function `Ω → E`. -/
theorem continuous_eval_continuousMap {Ω : Type v} [TopologicalSpace Ω] [LocallyCompactSpace Ω]
    (φ : C(Ω, CentreSOT E)) (s : C(Ω, E)) :
    Continuous fun x ↦ ((φ x).toCentre : E →L[ℂ] E) (s x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x₀
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_on_of_isCompact φ.continuous hK_comp
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ x in 𝓝 x₀, ‖s x - s x₀‖ < ε / (2 * (C + 1)) := by
    have hs := Metric.tendsto_nhds.mp (s.continuous.tendsto x₀) (ε / (2 * (C + 1))) (by positivity)
    exact hs.mono fun x hx ↦ by simpa [dist_eq_norm] using hx
  have h2 : ∀ᶠ x in 𝓝 x₀,
      ‖((φ x).toCentre : E →L[ℂ] E) (s x₀) - ((φ x₀).toCentre : E →L[ℂ] E) (s x₀)‖ < ε / 2 := by
    have hφ := Metric.tendsto_nhds.mp
      ((continuous_apply φ.continuous (s x₀)).tendsto x₀) (ε / 2) (half_pos hε)
    exact hφ.mono fun x hx ↦ by simpa [dist_eq_norm] using hx
  filter_upwards [hK_nhds, h1, h2] with x hxK hx1 hx2
  rw [dist_eq_norm]
  have hsplit : ((φ x).toCentre : E →L[ℂ] E) (s x) - ((φ x₀).toCentre : E →L[ℂ] E) (s x₀) =
      ((φ x).toCentre : E →L[ℂ] E) (s x - s x₀) +
        (((φ x).toCentre : E →L[ℂ] E) (s x₀) - ((φ x₀).toCentre : E →L[ℂ] E) (s x₀)) := by
    rw [map_sub]
    abel
  rw [hsplit]
  have hC_bound : ‖((φ x).toCentre : E →L[ℂ] E) (s x - s x₀)‖ < ε / 2 := by
    calc ‖((φ x).toCentre : E →L[ℂ] E) (s x - s x₀)‖
        ≤ ‖((φ x).toCentre : E →L[ℂ] E)‖ * ‖s x - s x₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖s x - s x₀‖ := mul_le_mul_of_nonneg_right (hC x hxK) (norm_nonneg _)
      _ ≤ (C + 1) * ‖s x - s x₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (2 * (C + 1))) :=
          mul_lt_mul_of_pos_left hx1 (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : C + 1 ≠ 0)]
  linarith [norm_add_le (((φ x).toCentre : E →L[ℂ] E) (s x - s x₀))
    (((φ x).toCentre : E →L[ℂ] E) (s x₀) - ((φ x₀).toCentre : E →L[ℂ] E) (s x₀))]

/-- On a locally compact space `Ω`, pairing a continuous `φ : C(Ω, CentreSOT E)` with
`s : C₀(Ω, E)` yields a continuous function `Ω → E`. -/
theorem continuous_eval_zeroAtInfty {Ω : Type v} [TopologicalSpace Ω] [LocallyCompactSpace Ω]
    (φ : C(Ω, CentreSOT E)) (s : C₀(Ω, E)) :
    Continuous fun x ↦ ((φ x).toCentre : E →L[ℂ] E) (s x) :=
  continuous_eval_continuousMap φ s.toContinuousMap

/-- A real scalar multiple of a central operator stays in `Centre E`. -/
lemma smul_mem_centre (t : ℝ) (T : Centre E) : t • (T : E →L[ℂ] E) ∈ Centre E := by
  rw [← Complex.coe_smul]
  exact ((t : ℂ) • T).property

/-- On a locally compact space `Ω`, for any continuous `φ : C(Ω, CentreSOT E)` and real scalar
`t : ℝ`, the exponential map `x ↦ exp (t • φ x)` is SOT-continuous. -/
theorem continuous_smul_exp {Ω : Type v} [TopologicalSpace Ω] [LocallyCompactSpace Ω]
    (φ : C(Ω, CentreSOT E)) (t : ℝ) :
    Continuous fun x ↦ ofCentre ⟨NormedSpace.exp (t • ((φ x).toCentre : E →L[ℂ] E)),
      exp_mem_centre (smul_mem_centre t (φ x).toCentre)⟩ := by
  let : CompleteSpace E := ComplexBanachLattice.completeSpace E
  rw [continuous_iff]
  intro z
  have hpow_cont : ∀ n : ℕ, Continuous fun x : Ω ↦
      ((t • ((φ x).toCentre : E →L[ℂ] E)) ^ n) z := by
    intro n
    induction n with
    | zero =>
      simpa only [pow_zero, one_apply_eq_self] using continuous_const
    | succ k ih =>
      have heq : (fun x : Ω ↦ ((t • ((φ x).toCentre : E →L[ℂ] E)) ^ (k + 1)) z) =
          fun x : Ω ↦ (((t • φ x).toCentre : E →L[ℂ] E)
            (((t • ((φ x).toCentre : E →L[ℂ] E)) ^ k) z)) := by
        ext x
        rw [pow_succ', mul_apply_eq_comp]
        rfl
      rw [heq]
      exact continuous_eval_continuousMap
        ⟨fun x ↦ t • φ x, (continuous_const : Continuous fun _ : Ω ↦ t).smul φ.continuous⟩
        ⟨_, ih⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x₀
  obtain ⟨C, _, hC⟩ := exists_norm_le_on_of_isCompact φ.continuous hK_comp
  have hexp_eq : ∀ x : Ω, NormedSpace.exp (t • ((φ x).toCentre : E →L[ℂ] E)) z =
      ∑' n : ℕ, (((Nat.factorial n : ℂ)⁻¹ : ℂ) •
        (((t • ((φ x).toCentre : E →L[ℂ] E)) ^ n) z)) := fun x ↦ by
    let A : E →L[ℂ] E := t • ((φ x).toCentre : E →L[ℂ] E)
    have hpowA : ∀ n : ℕ, ‖A ^ n‖ ≤ ‖A‖ ^ n := fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa only [pow_zero, ContinuousLinearMap.one_def] using
          (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ E‖ ≤ 1)
      · exact norm_pow_le' A hn
    have hsumA : Summable fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ • (A ^ n) := by
      refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖A‖) fun n ↦ ?_
      rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hpowA n) (Nat.cast_nonneg _)
    rw [NormedSpace.exp_eq_tsum ℂ]
    change (ContinuousLinearMap.apply ℂ E z) (∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ • (A ^ n)) = _
    rw [(ContinuousLinearMap.apply ℂ E z).map_tsum hsumA]
    rfl
  simp_rw [toCentre_ofCentre]
  have hfn_eq : (fun x ↦ NormedSpace.exp (t • ((φ x).toCentre : E →L[ℂ] E)) z) =
      fun x ↦ ∑' n : ℕ, (((Nat.factorial n : ℂ)⁻¹ : ℂ) •
        (((t • ((φ x).toCentre : E →L[ℂ] E)) ^ n) z)) := funext hexp_eq
  rw [hfn_eq]
  have hsum_bound : ContinuousOn (fun x : Ω ↦
      ∑' n : ℕ, (((Nat.factorial n : ℂ)⁻¹ : ℂ) •
        (((t • ((φ x).toCentre : E →L[ℂ] E)) ^ n) z))) K := by
    refine continuousOn_tsum
      (u := fun n : ℕ ↦ (|t| * C) ^ n / (Nat.factorial n : ℝ) * ‖z‖)
      (fun n ↦ (continuous_const.smul (hpow_cont n)).continuousOn)
      ((Real.summable_pow_div_factorial (|t| * C)).mul_right ‖z‖) fun n x hx ↦ ?_
    have hA_le : ‖t • ((φ x).toCentre : E →L[ℂ] E)‖ ≤ |t| * C := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg t)
    have hpow_le : ‖(t • ((φ x).toCentre : E →L[ℂ] E)) ^ n‖ ≤ (|t| * C) ^ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa only [pow_zero, ContinuousLinearMap.one_def] using
          (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ E‖ ≤ 1)
      · exact (norm_pow_le' _ hn).trans (pow_le_pow_left₀ (norm_nonneg _) hA_le n)
    calc ‖(Nat.factorial n : ℂ)⁻¹ • (((t • ((φ x).toCentre : E →L[ℂ] E)) ^ n) z)‖
        = (Nat.factorial n : ℝ)⁻¹ * ‖((t • ((φ x).toCentre : E →L[ℂ] E)) ^ n) z‖ := by
          rw [norm_smul, norm_inv, Complex.norm_natCast]
      _ ≤ (Nat.factorial n : ℝ)⁻¹ * (‖(t • ((φ x).toCentre : E →L[ℂ] E)) ^ n‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
      _ ≤ (Nat.factorial n : ℝ)⁻¹ * ((|t| * C) ^ n * ‖z‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg z)) (by positivity)
      _ = (|t| * C) ^ n / (Nat.factorial n : ℝ) * ‖z‖ := by ring
  exact hsum_bound.continuousAt hK_nhds

end Basic

end CentreSOT

/-! ### Bounded SOT-Continuous Central Functions (`CbCentreSOT`) -/

/-- The space $C_b(\Omega, \mathcal{Z}(E)_{\mathbf{s}})$ of uniformly operator-norm-bounded
SOT-continuous functions $\Omega \to \mathcal{Z}(E)_{\mathbf{s}}$. -/
structure CbCentreSOT (Ω : Type v) (E : Type u) [TopologicalSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E] where
  /-- Underlying SOT-continuous function into `CentreSOT E`. -/
  toContinuousMap : C(Ω, CentreSOT E)
  /-- Operator-norm boundedness on `Ω`. -/
  bdd' : ∃ C : ℝ, ∀ x : Ω, ‖((toContinuousMap x).toCentre : E →L[ℂ] E)‖ ≤ C

namespace CbCentreSOT

section Basics

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

instance instFunLike : FunLike (CbCentreSOT Ω E) Ω (Centre E) where
  coe f x := (f.toContinuousMap x).toCentre
  coe_injective f g h := by
    cases f with | mk fc fb => cases g with | mk gc gb =>
    congr 1
    exact ContinuousMap.ext fun x ↦ CentreSOT.ext (congrFun h x)

@[ext]
theorem ext {φ ψ : CbCentreSOT Ω E} (h : ∀ x : Ω, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

theorem coe_toContinuousMap (φ : CbCentreSOT Ω E) (x : Ω) :
    (φ.toContinuousMap x).toCentre = φ x := rfl

theorem continuous_sot (φ : CbCentreSOT Ω E) :
    Continuous fun x ↦ CentreSOT.ofCentre (φ x) :=
  φ.toContinuousMap.continuous

theorem continuous_apply (φ : CbCentreSOT Ω E) (z : E) :
    Continuous fun x ↦ ((φ x : E →L[ℂ] E) z) :=
  CentreSOT.continuous_apply φ.toContinuousMap.continuous z

/-- Every `φ : CbCentreSOT Ω E` has a nonnegative uniform operator-norm bound. -/
theorem bounded (φ : CbCentreSOT Ω E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Ω, ‖(φ x : E →L[ℂ] E)‖ ≤ C := by
  obtain ⟨C, hC⟩ := φ.bdd'
  exact ⟨max C 0, le_max_right C 0, fun x ↦ (hC x).trans (le_max_left C 0)⟩

theorem bddAbove_norm (φ : CbCentreSOT Ω E) :
    BddAbove (Set.range fun x : Ω ↦ ‖(φ x : E →L[ℂ] E)‖) := by
  obtain ⟨C, _, hC⟩ := φ.bounded
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

/-- Construct `φ : CbCentreSOT Ω E` from a compact-domain SOT-continuous map. -/
@[expose]
def ofCompact [CompactSpace Ω] (φ : C(Ω, CentreSOT E)) : CbCentreSOT Ω E where
  toContinuousMap := φ
  bdd' := by
    obtain ⟨C, _, hC⟩ := CentreSOT.exists_norm_le_on_of_isCompact φ.continuous isCompact_univ
    exact ⟨C, fun x ↦ hC x (Set.mem_univ x)⟩

@[simp]
theorem ofCompact_apply [CompactSpace Ω] (φ : C(Ω, CentreSOT E)) (x : Ω) :
    ofCompact φ x = (φ x).toCentre := rfl

variable (Ω) in
/-- Constant map in `CbCentreSOT Ω E`. -/
@[expose]
def const (T : Centre E) : CbCentreSOT Ω E where
  toContinuousMap := ContinuousMap.const Ω (CentreSOT.ofCentre T)
  bdd' := ⟨‖(T : E →L[ℂ] E)‖, fun _ ↦ le_rfl⟩

@[simp]
theorem const_apply (T : Centre E) (x : Ω) : const Ω T x = T := rfl

instance instZero : Zero (CbCentreSOT Ω E) := ⟨const Ω 0⟩
instance instOne : One (CbCentreSOT Ω E) := ⟨const Ω 1⟩

instance instAdd : Add (CbCentreSOT Ω E) where
  add φ ψ :=
    { toContinuousMap := ⟨fun x ↦ φ.toContinuousMap x + ψ.toContinuousMap x,
        φ.toContinuousMap.continuous.add ψ.toContinuousMap.continuous⟩
      bdd' := by
        obtain ⟨C₁, _, h₁⟩ := φ.bounded
        obtain ⟨C₂, _, h₂⟩ := ψ.bounded
        refine ⟨C₁ + C₂, fun x ↦ ?_⟩
        calc ‖((φ x + ψ x : Centre E) : E →L[ℂ] E)‖
            ≤ ‖(φ x : E →L[ℂ] E)‖ + ‖(ψ x : E →L[ℂ] E)‖ := norm_add_le _ _
          _ ≤ C₁ + C₂ := add_le_add (h₁ x) (h₂ x) }

instance instNeg : Neg (CbCentreSOT Ω E) where
  neg φ :=
    { toContinuousMap := ⟨fun x ↦ -φ.toContinuousMap x,
        φ.toContinuousMap.continuous.neg⟩
      bdd' := by
        obtain ⟨C, _, h⟩ := φ.bounded
        refine ⟨C, fun x ↦ ?_⟩
        dsimp only [ContinuousMap.coe_mk]
        rw [CentreSOT.toCentre_neg, Centre.coe_neg, norm_neg]
        exact h x }

instance instSub : Sub (CbCentreSOT Ω E) where
  sub φ ψ :=
    { toContinuousMap := ⟨fun x ↦ φ.toContinuousMap x - ψ.toContinuousMap x,
        φ.toContinuousMap.continuous.sub ψ.toContinuousMap.continuous⟩
      bdd' := by
        obtain ⟨C₁, _, h₁⟩ := φ.bounded
        obtain ⟨C₂, _, h₂⟩ := ψ.bounded
        refine ⟨C₁ + C₂, fun x ↦ ?_⟩
        calc ‖((φ x - ψ x : Centre E) : E →L[ℂ] E)‖
            ≤ ‖(φ x : E →L[ℂ] E)‖ + ‖(ψ x : E →L[ℂ] E)‖ := norm_sub_le _ _
          _ ≤ C₁ + C₂ := add_le_add (h₁ x) (h₂ x) }

instance instMul : Mul (CbCentreSOT Ω E) where
  mul φ ψ :=
    { toContinuousMap :=
        { toFun x := φ.toContinuousMap x * ψ.toContinuousMap x
          continuous_toFun := by
            obtain ⟨C, _, hC⟩ := φ.bounded
            rw [continuous_induced_rng]
            change Continuous fun x ↦ ContinuousLinearMap.toPointwiseConvergenceCLM ℂ
              (RingHom.id ℂ) E E (((φ x : E →L[ℂ] E)).comp (ψ x : E →L[ℂ] E))
            rw [← continuousOn_univ]
            refine ContinuousLinearMap.continuousOn_pointwise_comp_of_norm_le
              ((continuous_induced_rng.mp φ.toContinuousMap.continuous).continuousOn)
              ((continuous_induced_rng.mp ψ.toContinuousMap.continuous).continuousOn)
              fun x _ ↦ hC x }
      bdd' := by
        obtain ⟨C₁, hC₁0, h₁⟩ := φ.bounded
        obtain ⟨C₂, _, h₂⟩ := ψ.bounded
        refine ⟨C₁ * C₂, fun x ↦ ?_⟩
        calc ‖((φ x * ψ x : Centre E) : E →L[ℂ] E)‖
            ≤ ‖(φ x : E →L[ℂ] E)‖ * ‖(ψ x : E →L[ℂ] E)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ C₁ * C₂ := mul_le_mul (h₁ x) (h₂ x) (norm_nonneg _) hC₁0 }

instance instSMulComplex : SMul ℂ (CbCentreSOT Ω E) where
  smul c φ :=
    { toContinuousMap := ⟨fun x ↦ c • φ.toContinuousMap x,
        (continuous_const : Continuous fun _ : Ω ↦ c).smul φ.toContinuousMap.continuous⟩
      bdd' := by
        obtain ⟨C, _, h⟩ := φ.bounded
        refine ⟨‖c‖ * C, fun x ↦ ?_⟩
        dsimp only [ContinuousMap.coe_mk]
        rw [CentreSOT.toCentre_smul_complex, Centre.coe_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg c) }

@[simp] theorem zero_apply (x : Ω) : (0 : CbCentreSOT Ω E) x = 0 := rfl
@[simp] theorem one_apply (x : Ω) : (1 : CbCentreSOT Ω E) x = 1 := rfl
@[simp] theorem add_apply (φ ψ : CbCentreSOT Ω E) (x : Ω) : (φ + ψ) x = φ x + ψ x := rfl
@[simp] theorem neg_apply (φ : CbCentreSOT Ω E) (x : Ω) : (-φ) x = -φ x := rfl
@[simp] theorem sub_apply (φ ψ : CbCentreSOT Ω E) (x : Ω) : (φ - ψ) x = φ x - ψ x := rfl
@[simp] theorem mul_apply (φ ψ : CbCentreSOT Ω E) (x : Ω) : (φ * ψ) x = φ x * ψ x := rfl
@[simp] theorem smul_apply (c : ℂ) (φ : CbCentreSOT Ω E) (x : Ω) : (c • φ) x = c • φ x := rfl

instance instCommRing : CommRing (CbCentreSOT Ω E) where
  add_assoc a b c := ext fun x ↦ add_assoc _ _ _
  zero_add a := ext fun x ↦ zero_add _
  add_zero a := ext fun x ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext fun x ↦ neg_add_cancel _
  add_comm a b := ext fun x ↦ add_comm _ _
  sub_eq_add_neg a b := ext fun x ↦ sub_eq_add_neg _ _
  mul_assoc a b c := ext fun x ↦ mul_assoc _ _ _
  one_mul a := ext fun x ↦ one_mul _
  mul_one a := ext fun x ↦ mul_one _
  zero_mul a := ext fun x ↦ zero_mul _
  mul_zero a := ext fun x ↦ mul_zero _
  left_distrib a b c := ext fun x ↦ left_distrib _ _ _
  right_distrib a b c := ext fun x ↦ right_distrib _ _ _
  mul_comm a b := ext fun x ↦ mul_comm _ _

instance instAlgebraComplex : Algebra ℂ (CbCentreSOT Ω E) where
  algebraMap :=
    { toFun c := const Ω (algebraMap ℂ (Centre E) c)
      map_one' := ext fun x ↦ by simp only [const_apply, one_apply, map_one]
      map_mul' a b := ext fun x ↦ by simp only [const_apply, mul_apply, map_mul]
      map_zero' := ext fun x ↦ by simp only [const_apply, zero_apply, map_zero]
      map_add' a b := ext fun x ↦ by simp only [const_apply, add_apply, map_add] }
  commutes' _ _ := mul_comm _ _
  smul_def' r φ := ext fun x ↦ by
    change (r • φ) x = (const Ω (algebraMap ℂ (Centre E) r) * φ) x
    simp only [smul_apply, mul_apply, const_apply, Algebra.smul_def]

@[simp]
theorem algebraMap_apply (c : ℂ) (x : Ω) :
    algebraMap ℂ (CbCentreSOT Ω E) c x = algebraMap ℂ (Centre E) c := (rfl)

/-- Supremum operator norm on $C_b(\Omega, \mathcal{Z}(E)_{\mathbf{s}})$. -/
instance instNorm : Norm (CbCentreSOT Ω E) where
  norm φ := sInf {C : ℝ | 0 ≤ C ∧ ∀ x : Ω, ‖(φ x : E →L[ℂ] E)‖ ≤ C}

lemma norm_def (φ : CbCentreSOT Ω E) :
    ‖φ‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ x : Ω, ‖(φ x : E →L[ℂ] E)‖ ≤ C} := rfl

theorem norm_nonneg' (φ : CbCentreSOT Ω E) : 0 ≤ ‖φ‖ :=
  Real.sInf_nonneg fun _ h ↦ h.1

theorem norm_le {φ : CbCentreSOT Ω E} {C : ℝ} (hC : 0 ≤ C) :
    ‖φ‖ ≤ C ↔ ∀ x : Ω, ‖(φ x : E →L[ℂ] E)‖ ≤ C := by
  refine ⟨fun h x ↦ ?_, fun h ↦ csInf_le ⟨0, fun _ hb ↦ hb.1⟩ ⟨hC, h⟩⟩
  rw [norm_def] at h
  obtain ⟨D, hD0, hD⟩ := φ.bounded
  exact (le_csInf (s := {B : ℝ | 0 ≤ B ∧ ∀ y : Ω, ‖(φ y : E →L[ℂ] E)‖ ≤ B})
    ⟨D, hD0, hD⟩ fun _ hb ↦ hb.2 x).trans h

theorem norm_coe_le_norm (φ : CbCentreSOT Ω E) (x : Ω) :
    ‖(φ x : E →L[ℂ] E)‖ ≤ ‖φ‖ :=
  (norm_le (norm_nonneg' φ)).mp le_rfl x

theorem norm_eq_iSup (φ : CbCentreSOT Ω E) :
    ‖φ‖ = ⨆ x : Ω, ‖(φ x : E →L[ℂ] E)‖ := by
  rcases isEmpty_or_nonempty Ω with hE | hNE
  · simp only [iSup_of_empty', Real.sSup_empty]
    exact le_antisymm ((norm_le le_rfl).mpr fun x ↦ hE.elim x) (norm_nonneg' _)
  · have : Nonempty Ω := hNE
    exact le_antisymm
      ((norm_le (le_ciSup_of_le φ.bddAbove_norm (Classical.arbitrary Ω)
        (norm_nonneg _))).mpr fun x ↦ le_ciSup φ.bddAbove_norm x)
      (ciSup_le (norm_coe_le_norm φ))

theorem norm_smul_eq (c : ℂ) (φ : CbCentreSOT Ω E) : ‖c • φ‖ = ‖c‖ * ‖φ‖ := by
  refine le_antisymm ?_ ?_
  · refine (norm_le (mul_nonneg (norm_nonneg c) (norm_nonneg' φ))).mpr fun x ↦ ?_
    rw [smul_apply, Centre.coe_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_coe_le_norm φ x) (norm_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp only [norm_zero, zero_mul]
      exact norm_nonneg' _
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hle : ‖φ‖ ≤ ‖c‖⁻¹ * ‖c • φ‖ := by
        refine (norm_le (mul_nonneg (inv_nonneg.mpr hcpos.le) (norm_nonneg' _))).mpr fun x ↦ ?_
        have hx := norm_coe_le_norm (c • φ) x
        rw [smul_apply, Centre.coe_smul, norm_smul] at hx
        exact (le_inv_mul_iff₀' hcpos).mpr (by simpa [mul_comm] using hx)
      exact (le_mul_inv_iff₀' hcpos).mp (by simpa [mul_comm] using hle)

instance instNormedAddCommGroup : NormedAddCommGroup (CbCentreSOT Ω E) where
  dist φ ψ := ‖-φ + ψ‖
  dist_self φ := by
    rw [neg_add_cancel]
    exact le_antisymm ((norm_le le_rfl).mpr fun _ ↦ by simp) (norm_nonneg' _)
  dist_comm φ ψ := by
    have h : -φ + ψ = -(-ψ + φ) := by abel
    rw [h]
    refine le_antisymm ?_ ?_
    · refine (norm_le (norm_nonneg' _)).mpr fun x ↦ ?_
      rw [neg_apply, Centre.coe_neg, norm_neg]
      exact norm_coe_le_norm _ x
    · refine (norm_le (norm_nonneg' _)).mpr fun x ↦ ?_
      simpa only [neg_apply, Centre.coe_neg, norm_neg] using norm_coe_le_norm (-(-ψ + φ)) x
  dist_triangle φ ψ χ := by
    have h : -φ + χ = (-φ + ψ) + (-ψ + χ) := by abel
    rw [h]
    exact (norm_le (add_nonneg (norm_nonneg' _) (norm_nonneg' _))).mpr fun x ↦
      (norm_add_le _ _).trans (add_le_add (norm_coe_le_norm _ x) (norm_coe_le_norm _ x))
  eq_of_dist_eq_zero {φ ψ} h := by
    have h0 : -φ + ψ = 0 := ext fun x ↦ by
      have hx : ‖((-φ + ψ) x : E →L[ℂ] E)‖ ≤ 0 := h ▸ norm_coe_le_norm (-φ + ψ) x
      have hzero := norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))
      simpa only [zero_apply, Centre.coe_zero] using Subtype.ext hzero
    exact neg_add_eq_zero.mp h0
  dist_eq _ _ := rfl

instance instNormedSpace : NormedSpace ℂ (CbCentreSOT Ω E) where
  norm_smul_le c φ := (norm_smul_eq c φ).le

instance instNormedCommRing : NormedCommRing (CbCentreSOT Ω E) where
  dist_eq _ _ := rfl
  norm_mul_le φ ψ := (norm_le (mul_nonneg (norm_nonneg' φ) (norm_nonneg' ψ))).mpr fun x ↦ by
    calc ‖((φ * ψ) x : E →L[ℂ] E)‖
        = ‖((φ x : E →L[ℂ] E)).comp (ψ x : E →L[ℂ] E)‖ := rfl
      _ ≤ ‖(φ x : E →L[ℂ] E)‖ * ‖(ψ x : E →L[ℂ] E)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖φ‖ * ‖ψ‖ := mul_le_mul (norm_coe_le_norm φ x) (norm_coe_le_norm ψ x)
        (norm_nonneg _) (norm_nonneg' φ)

instance instNormedAlgebra : NormedAlgebra ℂ (CbCentreSOT Ω E) where
  norm_smul_le c φ := (norm_smul_eq c φ).le

end Basics

end CbCentreSOT

/-! ### Multiplication Operators on $C_0(\Omega, E)$ (`defn:mop1`) -/

section MultiplicationOperators

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- Maximal domain $D(\mathcal{M}_\phi) = \{s \in C_0(\Omega, E) \mid
\phi(\cdot)s(\cdot) \in C_0(\Omega, E)\}$ of the multiplication operator induced by `φ`. -/
def multOpDomain (φ : C(Ω, CentreSOT E)) : Submodule ℂ C₀(Ω, E) where
  carrier := {s : C₀(Ω, E) |
    Tendsto (fun x ↦ ((φ x).toCentre : E →L[ℂ] E) (s x)) (cocompact Ω) (𝓝 0)}
  zero_mem' := by simp only [Set.mem_ofPred_eq, zero_apply, map_zero, tendsto_const_nhds]
  add_mem' {s₁ s₂} h₁ h₂ := by
    simpa only [Set.mem_ofPred_eq, add_apply, map_add, add_zero] using h₁.add h₂
  smul_mem' c {s} h := by
    simpa only [Set.mem_ofPred_eq, smul_apply, map_smul, smul_zero] using h.const_smul c

omit [LocallyCompactSpace Ω] in
lemma multOpDomain_def (φ : C(Ω, CentreSOT E)) :
    (multOpDomain φ : Set C₀(Ω, E)) =
      {s : C₀(Ω, E) | Tendsto (fun x ↦ ((φ x).toCentre : E →L[ℂ] E) (s x)) (cocompact Ω) (𝓝 0)} :=
  (rfl)

omit [LocallyCompactSpace Ω] in
@[simp]
theorem mem_multOpDomain_iff (φ : C(Ω, CentreSOT E)) (s : C₀(Ω, E)) :
    s ∈ multOpDomain φ ↔
      Tendsto (fun x ↦ ((φ x).toCentre : E →L[ℂ] E) (s x)) (cocompact Ω) (𝓝 0) :=
  Iff.rfl

/-- Application map of `multOp φ` on `multOpDomain φ`, landing in `C₀(Ω, E)`. -/
def multOpApply (φ : C(Ω, CentreSOT E)) (s : multOpDomain φ) : C₀(Ω, E) where
  toFun x := ((φ x).toCentre : E →L[ℂ] E) ((s : C₀(Ω, E)) x)
  continuous_toFun := CentreSOT.continuous_eval_zeroAtInfty φ (s : C₀(Ω, E))
  zero_at_infty' := s.property

@[simp]
theorem multOpApply_apply (φ : C(Ω, CentreSOT E)) (s : multOpDomain φ) (x : Ω) :
    multOpApply φ s x = ((φ x).toCentre : E →L[ℂ] E) ((s : C₀(Ω, E)) x) := (rfl)

/-- The **multiplication operator** $(\mathcal{M}_\phi, D(\mathcal{M}_\phi))$ on $C_0(\Omega, E)$
induced by a continuous function $\phi : \Omega \to \mathcal{Z}(E)_{\mathbf{s}}$ (`defn:mop1`). -/
def multOp (φ : C(Ω, CentreSOT E)) : C₀(Ω, E) →ₗ.[ℂ] C₀(Ω, E) where
  domain := multOpDomain φ
  toFun :=
    { toFun := multOpApply φ
      map_add' _ _ := by ext x; simp [map_add]
      map_smul' _ _ := by ext x; simp [map_smul] }

lemma multOp_def (φ : C(Ω, CentreSOT E)) :
    multOp φ = {
      domain := multOpDomain φ
      toFun :=
        { toFun := multOpApply φ
          map_add' _ _ := by ext x; simp [map_add]
          map_smul' _ _ := by ext x; simp [map_smul] } } := (rfl)

@[simp]
theorem multOp_domain (φ : C(Ω, CentreSOT E)) : (multOp φ).domain = multOpDomain φ := (rfl)

@[simp]
theorem multOp_apply (φ : C(Ω, CentreSOT E)) (s : (multOp φ).domain) (x : Ω) :
    (multOp φ s) x = ((φ x).toCentre : E →L[ℂ] E) ((s : C₀(Ω, E)) x) := (rfl)

end MultiplicationOperators

section BoundedMultiplicationOperators

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- Bounded multiplication operator $\mathcal{M}_\phi \in \mathscr{L}(C_0(\Omega, E))$ induced
by $\phi \in C_b(\Omega, \mathcal{Z}(E)_{\mathbf{s}})$. -/
def multOpCLM (φ : CbCentreSOT Ω E) : C₀(Ω, E) →L[ℂ] C₀(Ω, E) :=
  let L : C₀(Ω, E) →ₗ[ℂ] C₀(Ω, E) :=
    { toFun s :=
        { toFun x := (φ x : E →L[ℂ] E) (s x)
          continuous_toFun := by
            rw [continuous_iff_continuousAt]
            intro x₀
            obtain ⟨C, _, hC⟩ := φ.bounded
            rw [ContinuousAt, Metric.tendsto_nhds]
            intro ε hε
            have h1 : ∀ᶠ x in 𝓝 x₀, ‖s x - s x₀‖ < ε / (2 * (C + 1)) := by
              have hs := Metric.tendsto_nhds.mp (s.continuous.tendsto x₀)
                (ε / (2 * (C + 1))) (by positivity)
              exact hs.mono fun x hx ↦ by simpa [dist_eq_norm] using hx
            have h2 : ∀ᶠ x in 𝓝 x₀,
                ‖(φ x : E →L[ℂ] E) (s x₀) - (φ x₀ : E →L[ℂ] E) (s x₀)‖ < ε / 2 := by
              have hφ := Metric.tendsto_nhds.mp
                ((φ.continuous_apply (s x₀)).tendsto x₀) (ε / 2) (half_pos hε)
              exact hφ.mono fun x hx ↦ by simpa [dist_eq_norm] using hx
            filter_upwards [h1, h2] with x hx1 hx2
            rw [dist_eq_norm]
            have hsplit : (φ x : E →L[ℂ] E) (s x) - (φ x₀ : E →L[ℂ] E) (s x₀) =
                (φ x : E →L[ℂ] E) (s x - s x₀) +
                  ((φ x : E →L[ℂ] E) (s x₀) - (φ x₀ : E →L[ℂ] E) (s x₀)) := by
              rw [map_sub]; abel
            rw [hsplit]
            have hC_bound : ‖(φ x : E →L[ℂ] E) (s x - s x₀)‖ < ε / 2 := by
              calc ‖(φ x : E →L[ℂ] E) (s x - s x₀)‖
                  ≤ ‖(φ x : E →L[ℂ] E)‖ * ‖s x - s x₀‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ (C + 1) * ‖s x - s x₀‖ :=
                    mul_le_mul_of_nonneg_right ((hC x).trans (by linarith)) (norm_nonneg _)
                _ < (C + 1) * (ε / (2 * (C + 1))) :=
                    mul_lt_mul_of_pos_left hx1 (by positivity)
                _ = ε / 2 := by field_simp [(by positivity : C + 1 ≠ 0)]
            linarith [norm_add_le ((φ x : E →L[ℂ] E) (s x - s x₀))
              ((φ x : E →L[ℂ] E) (s x₀) - (φ x₀ : E →L[ℂ] E) (s x₀))]
          zero_at_infty' := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            have hs0 : Tendsto (fun x ↦ ‖φ‖ * ‖s x‖) (cocompact Ω) (𝓝 0) := by
              simpa only [mul_zero] using tendsto_const_nhds.mul
                (tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty s))
            refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hs0
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm x) (norm_nonneg _)) }
      map_add' _ _ := by ext x; simp [map_add]
      map_smul' _ _ := by ext x; simp [map_smul] }
  L.mkContinuous ‖φ‖ fun s ↦ by
    refine (ZeroAtInftyContinuousMap.norm_le
      (mul_nonneg (norm_nonneg φ) (norm_nonneg s))).mpr fun x ↦ ?_
    calc ‖L s x‖ = ‖(φ x : E →L[ℂ] E) (s x)‖ := rfl
      _ ≤ ‖(φ x : E →L[ℂ] E)‖ * ‖s x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖φ‖ * ‖s‖ := mul_le_mul (φ.norm_coe_le_norm x)
          (ZeroAtInftyContinuousMap.norm_coe_le_norm s x) (norm_nonneg _) (norm_nonneg φ)

@[simp]
theorem multOpCLM_apply (φ : CbCentreSOT Ω E) (s : C₀(Ω, E)) (x : Ω) :
    multOpCLM φ s x = (φ x : E →L[ℂ] E) (s x) := (rfl)

theorem multOpCLM_norm_le (φ : CbCentreSOT Ω E) : ‖multOpCLM φ‖ ≤ ‖φ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun s ↦
    (ZeroAtInftyContinuousMap.norm_le (mul_nonneg (norm_nonneg φ) (norm_nonneg s))).mpr fun x ↦ by
      calc ‖multOpCLM φ s x‖ = ‖(φ x : E →L[ℂ] E) (s x)‖ := rfl
        _ ≤ ‖(φ x : E →L[ℂ] E)‖ * ‖s x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖φ‖ * ‖s‖ := mul_le_mul (φ.norm_coe_le_norm x)
            (ZeroAtInftyContinuousMap.norm_coe_le_norm s x) (norm_nonneg _) (norm_nonneg φ)

/-- Bounded `φ : CbCentreSOT Ω E` induces a central operator `multOpCLM φ ∈ Centre C₀(Ω, E)`. -/
theorem multOpCLM_mem_centre (φ : CbCentreSOT Ω E) : multOpCLM φ ∈ Centre C₀(Ω, E) := by
  refine ⟨‖φ‖, norm_nonneg φ, fun s ↦ ?_⟩
  rw [ZeroAtInftyContinuousMap.le_def]
  intro x
  rw [ZeroAtInftyContinuousMap.complex_modulus_apply, smul_apply,
    ZeroAtInftyContinuousMap.complex_modulus_apply, multOpCLM_apply]
  exact (modulus_apply_le_opNorm_smul (φ x) (s x)).trans
    (smul_le_smul_of_nonneg_right (φ.norm_coe_le_norm x) (modulus_nonneg (s x)))

@[simp]
theorem multOpCLM_one : multOpCLM (1 : CbCentreSOT Ω E) = ContinuousLinearMap.id ℂ C₀(Ω, E) := by
  ext s x; simp

@[simp]
theorem multOpCLM_zero : multOpCLM (0 : CbCentreSOT Ω E) = 0 := by
  ext s x; simp

@[simp]
theorem multOpCLM_add (φ ψ : CbCentreSOT Ω E) :
    multOpCLM (φ + ψ) = multOpCLM φ + multOpCLM ψ := by
  ext s x; simp

@[simp]
theorem multOpCLM_sub (φ ψ : CbCentreSOT Ω E) :
    multOpCLM (φ - ψ) = multOpCLM φ - multOpCLM ψ := by
  ext s x; simp

@[simp]
theorem multOpCLM_smul (c : ℂ) (φ : CbCentreSOT Ω E) :
    multOpCLM (c • φ) = c • multOpCLM φ := by
  ext s x; simp

@[simp]
theorem multOpCLM_mul (φ ψ : CbCentreSOT Ω E) :
    multOpCLM (φ * ψ) = (multOpCLM φ).comp (multOpCLM ψ) := by
  ext s x; simp

@[simp]
theorem multOpCLM_algebraMap (c : ℂ) :
    multOpCLM (algebraMap ℂ (CbCentreSOT Ω E) c) = algebraMap ℂ (C₀(Ω, E) →L[ℂ] C₀(Ω, E)) c := by
  ext s x
  rw [multOpCLM_apply, CbCentreSOT.algebraMap_apply, Centre.coe_algebraMap,
    Algebra.algebraMap_eq_smul_one]
  simp [one_apply_eq_self]

/-- When `Ω` is locally compact, `multOpCLM φ` agrees with `multOp φ.toContinuousMap` on domain
`⊤`. -/
theorem multOpCLM_eq_toPMap [LocallyCompactSpace Ω] (φ : CbCentreSOT Ω E) :
    ((multOpCLM φ : C₀(Ω, E) →L[ℂ] C₀(Ω, E)) : C₀(Ω, E) →ₗ[ℂ] C₀(Ω, E)).toPMap ⊤ =
      multOp φ.toContinuousMap := by
  refine LinearPMap.ext ?_ ?_
  · ext s
    simp only [LinearMap.toPMap_domain, Submodule.mem_top, true_iff]
    rw [multOp_domain, mem_multOpDomain_iff, tendsto_zero_iff_norm_tendsto_zero]
    have hs0 : Tendsto (fun x ↦ ‖φ‖ * ‖s x‖) (cocompact Ω) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty s))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hs0
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm x) (norm_nonneg _))
  · intro s _ _
    ext x
    change (multOpCLM φ s) x = (multOp φ.toContinuousMap ⟨s, _⟩) x
    rw [multOpCLM_apply, multOp_apply, CbCentreSOT.coe_toContinuousMap]

end BoundedMultiplicationOperators

/-! ### Pointwise Exponential and Multiplication Semigroup Operators (`defn:msg1`) -/

section MultiplicationSemigroups

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- The SOT-continuous pointwise exponential function $x \mapsto e^{t\phi(x)}$ in
$C(\Omega, \mathcal{Z}(E)_{\mathbf{s}})$. -/
def pointwiseExp (φ : C(Ω, CentreSOT E)) (t : ℝ) : C(Ω, CentreSOT E) where
  toFun x := CentreSOT.ofCentre ⟨NormedSpace.exp (t • ((φ x).toCentre : E →L[ℂ] E)),
    exp_mem_centre (CentreSOT.smul_mem_centre t (φ x).toCentre)⟩
  continuous_toFun := CentreSOT.continuous_smul_exp φ t

@[simp]
theorem pointwiseExp_apply (φ : C(Ω, CentreSOT E)) (t : ℝ) (x : Ω) :
    ((pointwiseExp φ t x).toCentre : E →L[ℂ] E) =
      NormedSpace.exp (t • ((φ x).toCentre : E →L[ℂ] E)) := (rfl)

/-- Under $\sup_{x \in \Omega} \|e^{t_0 \phi(x)}\| < \infty$ for some $t_0 \in (0, 1]$, the
exponential map $x \mapsto e^{t\phi(x)}$ belongs to $C_b(\Omega, \mathcal{Z}(E)_{\mathbf{s}})$ for
every $t \ge 0$. -/
def pointwiseExpCb (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ) (ht_nonneg : 0 ≤ t) : CbCentreSOT Ω E where
  toContinuousMap := pointwiseExp φ t
  bdd' := by
    obtain ⟨t₀, ⟨ht₀_pos, _⟩, M, hM⟩ := ht
    refine ⟨(max 1 M) ^ (t / t₀), fun x ↦ ?_⟩
    rw [pointwiseExp_apply]
    exact norm_exp_smul_le_max_one_rpow (φ x).toCentre ht₀_pos ht_nonneg
      (hM (Set.mem_range_self x))

@[simp]
theorem pointwiseExpCb_apply (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ) (ht_nonneg : 0 ≤ t) (x : Ω) :
    ((pointwiseExpCb φ ht t ht_nonneg x : E →L[ℂ] E)) =
      NormedSpace.exp (t • ((φ x).toCentre : E →L[ℂ] E)) := (rfl)

/-- The bounded multiplication operator $\mathcal{T}_\phi(t)s(x) := e^{t\phi(x)} s(x)$ on
$C_0(\Omega, E)$ for $t \ge 0$ (`defn:msg1`). -/
def multSemigroupOp (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ≥0) : C₀(Ω, E) →L[ℂ] C₀(Ω, E) :=
  multOpCLM (pointwiseExpCb φ ht (t : ℝ) t.2)

@[simp]
theorem multSemigroupOp_apply (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ≥0) (s : C₀(Ω, E)) (x : Ω) :
    multSemigroupOp φ ht t s x =
      NormedSpace.exp ((t : ℝ) • ((φ x).toCentre : E →L[ℂ] E)) (s x) := (rfl)

@[simp]
theorem multSemigroupOp_zero (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖)) :
    multSemigroupOp φ ht 0 = ContinuousLinearMap.id ℂ C₀(Ω, E) := by
  let : CompleteSpace E := ComplexBanachLattice.completeSpace E
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  ext s x
  simp [zero_smul, NormedSpace.exp_zero]

@[simp]
theorem multSemigroupOp_add (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (s t : ℝ≥0) :
    multSemigroupOp φ ht (s + t) =
      (multSemigroupOp φ ht s).comp (multSemigroupOp φ ht t) := by
  let : CompleteSpace E := ComplexBanachLattice.completeSpace E
  ext f x
  simp only [multSemigroupOp_apply, ContinuousLinearMap.comp_apply]
  have hexp :
      NormedSpace.exp (((s + t : ℝ≥0) : ℝ) • ((φ x).toCentre : E →L[ℂ] E)) =
        (NormedSpace.exp ((s : ℝ) • ((φ x).toCentre : E →L[ℂ] E))).comp
          (NormedSpace.exp ((t : ℝ) • ((φ x).toCentre : E →L[ℂ] E))) := by
    have h := ContinuousLinearMap.exp_add_smul ((φ x).toCentre : E →L[ℂ] E)
      ((s : ℝ) : ℂ) ((t : ℝ) : ℂ)
    rwa [← Complex.ofReal_add, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul,
      ← NNReal.coe_add] at h
  rw [hexp, ContinuousLinearMap.comp_apply]

theorem multSemigroupOp_mem_centre (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ≥0) : multSemigroupOp φ ht t ∈ Centre C₀(Ω, E) :=
  multOpCLM_mem_centre _

theorem norm_multSemigroupOp_le (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ≥0) :
    ‖multSemigroupOp φ ht t‖ ≤ ‖pointwiseExpCb φ ht (t : ℝ) t.2‖ :=
  multOpCLM_norm_le _

end MultiplicationSemigroups

end Papers.arxiv_2510_03607
