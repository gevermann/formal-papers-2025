module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Anna L. Mazzucato, Helena J. Nussenzveig Lopes, "Pseudomeasure distributions for
   nonseparable, nonlocal mean field games", arXiv:2512.11210 (v1),
   https://arxiv.org/abs/2512.11210v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2512_11210.Spaces

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.CompactOpen

/-!
# Space-Time Wiener and Pseudomeasure Spaces

This module develops the space-time Banach spaces and bilinear pairings from Sections
`functionSpacesOperatorEstimates`, `convergenceSection`, and Appendix `appendix` of
`arXiv:2512.11210v1` under standard Lean axioms: `spaceTimeFourierCoeff`, `SpaceTimeWiener`,
`VecSpaceTimeWiener`, `SpaceTimePseudomeasure`, `mulWienerPseudomeasure`, and `spaceTimePairing`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2512_11210

private lemma tendsto_finset_sum_nat {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    simp_rw [Finset.sum_insert hxs]
    exact (h x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private def hermitianSpaceTimeLpSubspace (d : ℕ) (T : ℝ) (p : ℝ≥0∞) :
    Submodule ℝ (lp (fun _ : Fin d → ℤ ↦ C(Set.Icc (0 : ℝ) T, ℂ)) p) where
  carrier := {c | ∀ (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T), c (-k) t = conj (c k t)}
  zero_mem' _ _ := by simp
  add_mem' {a b} ha hb k t := by simp [ha k t, hb k t]
  smul_mem' r a ha k t := by
    change (r : ℂ) * a (-k) t = conj ((r : ℂ) * a k t); rw [ha k t, map_mul, conj_ofReal]

private lemma isClosed_hermitianSpaceTimeLpSubspace (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (hermitianSpaceTimeLpSubspace d T p :
      Set (lp (fun _ : Fin d → ℤ ↦ C(Set.Icc (0 : ℝ) T, ℂ)) p)) := by
  let E := lp (fun _ : Fin d → ℤ ↦ C(Set.Icc (0 : ℝ) T, ℂ)) p
  have heq : (hermitianSpaceTimeLpSubspace d T p : Set E) =
      ⋂ (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T), {c : E | c (-k) t = conj (c k t)} := by
    ext c; simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]; rfl
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_iInter fun t ↦ isClosed_eq
    ((ContinuousMap.evalCLM ℂ t).continuous.comp
      (lp.evalCLM ℝ (fun _ : Fin d → ℤ ↦ C(Set.Icc (0 : ℝ) T, ℂ)) p (-k)).continuous)
    (Complex.continuous_conj.comp <| (ContinuousMap.evalCLM ℂ t).continuous.comp
      (lp.evalCLM ℝ (fun _ : Fin d → ℤ ↦ C(Set.Icc (0 : ℝ) T, ℂ)) p k).continuous)

/-! ### 1. Space-Time Fourier Modes and Space-Time Wiener Algebras $\mathcal{B}_\beta$ -/

private def torusFourierCoeffCLM {d : ℕ} (k : Fin d → ℤ) : C(Torus d, ℝ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ torusFourierCoeff g k
      map_add' := fun g₁ g₂ ↦ torusFourierCoeff_add
        (g₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (g₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) k
      map_smul' := fun r g ↦ by
        simp only [ContinuousMap.coe_smul, torusFourierCoeff_smul, RingHom.id_apply,
          Complex.real_smul] }
    1 fun g ↦ by simpa using norm_torusFourierCoeff_le_norm g k

/-- Time-dependent spatial Fourier coefficient
$t \mapsto \int_{\mathbb{T}^d} e^{-i k \cdot x} f(x, t)\,dx$ on $\mathbb{T}^d \times [0, T]$. -/
def spaceTimeFourierCoeff {d : ℕ} {T : ℝ}
    (f : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)) (k : Fin d → ℤ) : C(Set.Icc (0 : ℝ) T, ℂ) where
  toFun t := torusFourierCoeff (fun x ↦ f (x, t)) k
  continuous_toFun := (torusFourierCoeffCLM k).continuous.comp
    (ContinuousMap.curry (f.comp ⟨Prod.swap, continuous_swap⟩)).continuous

private def sliceCont {d : ℕ} {T : ℝ} (f : C(Torus d × Set.Icc (0 : ℝ) T, ℝ))
    (t : Set.Icc (0 : ℝ) T) : C(Torus d, ℝ) :=
  ⟨fun x ↦ f (x, t), f.continuous.comp (continuous_id.prodMk continuous_const)⟩

@[simp] theorem spaceTimeFourierCoeff_apply {d : ℕ} {T : ℝ}
    (f : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)) (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
    spaceTimeFourierCoeff f k t = torusFourierCoeff (fun x ↦ f (x, t)) k := by rfl
@[simp] theorem spaceTimeFourierCoeff_zero {d : ℕ} {T : ℝ} (k : Fin d → ℤ) :
    spaceTimeFourierCoeff (0 : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)) k = 0 := by
  ext t; exact torusFourierCoeff_zero_fn k
theorem spaceTimeFourierCoeff_add {d : ℕ} {T : ℝ}
    (f g : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)) (k : Fin d → ℤ) :
    spaceTimeFourierCoeff (f + g) k = spaceTimeFourierCoeff f k + spaceTimeFourierCoeff g k := by
  ext t; exact (torusFourierCoeffCLM k).map_add (sliceCont f t) (sliceCont g t)
@[simp] theorem spaceTimeFourierCoeff_neg {d : ℕ} {T : ℝ}
    (f : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)) (k : Fin d → ℤ) :
    spaceTimeFourierCoeff (-f) k = -spaceTimeFourierCoeff f k := by
  ext t; exact torusFourierCoeff_neg (fun x ↦ f (x, t)) k
theorem spaceTimeFourierCoeff_sub {d : ℕ} {T : ℝ}
    (f g : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)) (k : Fin d → ℤ) :
    spaceTimeFourierCoeff (f - g) k = spaceTimeFourierCoeff f k - spaceTimeFourierCoeff g k := by
  rw [sub_eq_add_neg, spaceTimeFourierCoeff_add, spaceTimeFourierCoeff_neg, sub_eq_add_neg]
@[simp] theorem spaceTimeFourierCoeff_smul {d : ℕ} {T : ℝ} (c : ℝ)
    (f : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)) (k : Fin d → ℤ) :
    spaceTimeFourierCoeff (c • f) k = c • spaceTimeFourierCoeff f k := by
  ext t; exact torusFourierCoeff_smul c (fun x ↦ f (x, t)) k
theorem spaceTimeFourierCoeff_neg_freq {d : ℕ} {T : ℝ}
    (f : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)) (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
    spaceTimeFourierCoeff f (-k) t = conj (spaceTimeFourierCoeff f k t) :=
  torusFourierCoeff_neg_freq (fun x ↦ f (x, t)) k
theorem norm_spaceTimeFourierCoeff_le {d : ℕ} {T : ℝ}
    (f : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)) (k : Fin d → ℤ) :
    ‖spaceTimeFourierCoeff f k‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun t ↦ (norm_torusFourierCoeff_le_norm
    (sliceCont f t) k).trans ((ContinuousMap.norm_le _ (norm_nonneg f)).2 fun x ↦
      f.norm_coe_le_norm (x, t))
theorem eq_of_spaceTimeFourierCoeff_eq {d : ℕ} {T : ℝ}
    {f g : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)}
    (h : ∀ k : Fin d → ℤ, spaceTimeFourierCoeff f k = spaceTimeFourierCoeff g k) : f = g := by
  ext ⟨x, t⟩; exact DFunLike.congr_fun (eq_of_torusFourierCoeff_eq (funext fun k ↦
    DFunLike.congr_fun (h k) t) : sliceCont f t = sliceCont g t) x

private lemma conj_tsum {ι : Type*} (u : ι → ℂ) : conj (∑' i, u i) = ∑' i, conj (u i) :=
  Complex.conjCLE.map_tsum

/-- Synthesis of a continuous real-valued function on $\mathbb{T}^d \times [0, T]$ from a
norm-summable family of continuous time-dependent Fourier modes. -/
def synthesizeSpaceTimeRealContinuous {d : ℕ} {T : ℝ}
    (c : (Fin d → ℤ) → C(Set.Icc (0 : ℝ) T, ℂ)) (hc : Summable fun k : Fin d → ℤ ↦ ‖c k‖) :
    C(Torus d × Set.Icc (0 : ℝ) T, ℝ) where
  toFun p := (∑' k : Fin d → ℤ, c k p.2 * torusFourier k p.1).re
  continuous_toFun := Complex.continuous_re.comp <| continuous_tsum
    (fun k ↦ ((c k).continuous.comp continuous_snd).mul
      ((torusFourier k).continuous.comp continuous_fst))
    hc fun k p ↦ by rw [norm_mul, norm_torusFourier_apply, mul_one]; exact (c k).norm_coe_le_norm _

@[simp] theorem spaceTimeFourierCoeff_synthesizeSpaceTimeRealContinuous {d : ℕ} {T : ℝ}
    {c : (Fin d → ℤ) → C(Set.Icc (0 : ℝ) T, ℂ)} (hc : Summable fun k : Fin d → ℤ ↦ ‖c k‖)
    (hconj : ∀ (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T), c (-k) t = conj (c k t))
    (k : Fin d → ℤ) : spaceTimeFourierCoeff (synthesizeSpaceTimeRealContinuous c hc) k = c k := by
  ext t
  have hct := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ (c n).norm_coe_le_norm t) hc
  have hcoe : (fun x : Torus d ↦ (synthesizeSpaceTimeRealContinuous c hc (x, t) : ℂ)) =
      fun x : Torus d ↦ ∑' n : Fin d → ℤ, c n t * torusFourier n x := by
    ext x
    have hS : conj (∑' n : Fin d → ℤ, c n t * torusFourier n x) =
        ∑' n : Fin d → ℤ, c n t * torusFourier n x := by
      rw [conj_tsum, ← (Equiv.neg (Fin d → ℤ)).tsum_eq (fun n ↦ c n t * torusFourier n x)]
      congr 1 with n; rw [Equiv.neg_apply, map_mul, ← hconj n t, ← torusFourier_neg]
    have him := Complex.conj_eq_iff_im.1 hS
    change ((∑' n : Fin d → ℤ, c n t * torusFourier n x).re : ℂ) = _
    nth_rw 2 [← Complex.re_add_im (∑' n : Fin d → ℤ, c n t * torusFourier n x)]; rw [him]; simp
  rw [spaceTimeFourierCoeff_apply, torusFourierCoeff_eq_torusFourierCoeffC, hcoe,
    torusFourierCoeffC_tsum hct]

/-- The space-time exponentially weighted Wiener space $\mathcal{B}_\beta$ on
$\mathbb{T}^d \times [0, T]$. -/
structure SpaceTimeWiener (d : ℕ) (T : ℝ) (β : ℝ) where
  /-- The underlying continuous real-valued function on `Torus d × Set.Icc (0 : ℝ) T`. -/
  toContinuousMap : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)
  /-- Summability of the $\beta$-weighted supremum norms of the Fourier modes. -/
  summable_fourierCoeff : Summable fun k : Fin d → ℤ ↦
    Real.exp (β * freqNorm k) * ‖spaceTimeFourierCoeff toContinuousMap k‖

namespace SpaceTimeWiener
variable {d : ℕ} {T β : ℝ}
private abbrev Dom (d : ℕ) (T : ℝ) := Torus d × Set.Icc (0 : ℝ) T
private abbrev ModeC (T : ℝ) := C(Set.Icc (0 : ℝ) T, ℂ)

private lemma summable_norm_of_exp (hβ : 0 ≤ β) {c : (Fin d → ℤ) → ModeC T}
    (hsum : Summable fun k : Fin d → ℤ ↦ Real.exp (β * freqNorm k) * ‖c k‖) :
    Summable fun k : Fin d → ℤ ↦ ‖c k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
    simpa using mul_le_mul_of_nonneg_right
      (Real.one_le_exp (mul_nonneg hβ (freqNorm_nonneg k))) (norm_nonneg (c k))) hsum

instance instFunLike : FunLike (SpaceTimeWiener d T β) (Torus d × Set.Icc (0 : ℝ) T) ℝ where
  coe f := f.toContinuousMap
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h
@[ext] theorem ext {f g : SpaceTimeWiener d T β} (h : ∀ p, f p = g p) : f = g := DFunLike.ext f g h
@[simp] theorem coe_toContinuousMap (f : SpaceTimeWiener d T β) :
    (f.toContinuousMap : Torus d × Set.Icc (0 : ℝ) T → ℝ) = f := by rfl
@[simp] theorem mk_apply (u : C(Torus d × Set.Icc (0 : ℝ) T, ℝ))
    (hu : Summable fun k : Fin d → ℤ ↦ Real.exp (β * freqNorm k) * ‖spaceTimeFourierCoeff u k‖)
    (p : Torus d × Set.Icc (0 : ℝ) T) : (⟨u, hu⟩ : SpaceTimeWiener d T β) p = u p := by rfl
theorem continuous (f : SpaceTimeWiener d T β) : Continuous f := f.toContinuousMap.continuous
theorem summable_norm_fourierCoeff (f : SpaceTimeWiener d T β) (hβ : 0 ≤ β) :
    Summable fun k : Fin d → ℤ ↦ ‖spaceTimeFourierCoeff f.toContinuousMap k‖ :=
  summable_norm_of_exp hβ f.summable_fourierCoeff
theorem ext_fourierCoeff {f g : SpaceTimeWiener d T β}
    (h : ∀ k : Fin d → ℤ,
      spaceTimeFourierCoeff f.toContinuousMap k = spaceTimeFourierCoeff g.toContinuousMap k) :
    f = g := by have hC := eq_of_spaceTimeFourierCoeff_eq h; ext p; exact DFunLike.congr_fun hC p

instance instZero : Zero (SpaceTimeWiener d T β) where zero := ⟨0, by simp⟩
@[simp] theorem zero_apply (p : Torus d × Set.Icc (0 : ℝ) T) :
    (0 : SpaceTimeWiener d T β) p = 0 := by rfl
@[simp] theorem coe_zero :
    ((0 : SpaceTimeWiener d T β) : Torus d × Set.Icc (0 : ℝ) T → ℝ) = 0 := by rfl
@[simp] theorem toContinuousMap_zero : (0 : SpaceTimeWiener d T β).toContinuousMap = 0 := by rfl
instance instAdd : Add (SpaceTimeWiener d T β) where
  add f g := ⟨f.toContinuousMap + g.toContinuousMap, Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (fun k ↦ by
      rw [spaceTimeFourierCoeff_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _))
    (f.summable_fourierCoeff.add g.summable_fourierCoeff)⟩
@[simp] theorem add_apply (f g : SpaceTimeWiener d T β) (p : Torus d × Set.Icc (0 : ℝ) T) :
    (f + g) p = f p + g p := by rfl
@[simp] theorem coe_add (f g : SpaceTimeWiener d T β) :
    (⇑(f + g) : Torus d × Set.Icc (0 : ℝ) T → ℝ) = ⇑f + ⇑g := by rfl
@[simp] theorem toContinuousMap_add (f g : SpaceTimeWiener d T β) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := by rfl
instance instNeg : Neg (SpaceTimeWiener d T β) where
  neg f := ⟨-f.toContinuousMap, f.summable_fourierCoeff.congr fun _ ↦ by simp⟩
@[simp] theorem neg_apply (f : SpaceTimeWiener d T β) (p : Torus d × Set.Icc (0 : ℝ) T) :
    (-f) p = -f p := by rfl
@[simp] theorem coe_neg (f : SpaceTimeWiener d T β) :
    (⇑(-f) : Torus d × Set.Icc (0 : ℝ) T → ℝ) = -⇑f := by rfl
@[simp] theorem toContinuousMap_neg (f : SpaceTimeWiener d T β) :
    (-f).toContinuousMap = -f.toContinuousMap := by rfl
instance instSub : Sub (SpaceTimeWiener d T β) where sub f g := f + -g
@[simp] theorem sub_apply (f g : SpaceTimeWiener d T β) (p : Torus d × Set.Icc (0 : ℝ) T) :
    (f - g) p = f p - g p := (sub_eq_add_neg (f p) (g p)).symm
@[simp] theorem coe_sub (f g : SpaceTimeWiener d T β) :
    (⇑(f - g) : Torus d × Set.Icc (0 : ℝ) T → ℝ) = ⇑f - ⇑g := by ext p; exact sub_apply f g p
@[simp] theorem toContinuousMap_sub (f g : SpaceTimeWiener d T β) :
    (f - g).toContinuousMap = f.toContinuousMap - g.toContinuousMap := by
  ext p; exact sub_apply f g p
instance instSMulReal : SMul ℝ (SpaceTimeWiener d T β) where
  smul c f := ⟨c • f.toContinuousMap, (f.summable_fourierCoeff.mul_left |c|).congr fun _ ↦ by
    rw [spaceTimeFourierCoeff_smul, norm_smul, Real.norm_eq_abs]; ring⟩
@[simp] theorem smul_apply (c : ℝ) (f : SpaceTimeWiener d T β) (p : Torus d × Set.Icc (0 : ℝ) T) :
    (c • f) p = c * f p := by rfl
@[simp] theorem coe_smul (c : ℝ) (f : SpaceTimeWiener d T β) :
    (⇑(c • f) : Torus d × Set.Icc (0 : ℝ) T → ℝ) = c • ⇑f := by rfl
@[simp] theorem toContinuousMap_smul (c : ℝ) (f : SpaceTimeWiener d T β) :
    (c • f).toContinuousMap = c • f.toContinuousMap := by rfl
instance instSMulNat : SMul ℕ (SpaceTimeWiener d T β) where smul n f := (n : ℝ) • f
instance instSMulInt : SMul ℤ (SpaceTimeWiener d T β) where smul n f := (n : ℝ) • f
instance instAddCommGroup : AddCommGroup (SpaceTimeWiener d T β) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun f n ↦ by ext p; change (n : ℝ) * f p = n • f p; rw [nsmul_eq_mul])
    (fun f n ↦ by ext p; change (n : ℝ) * f p = n • f p; rw [zsmul_eq_mul])
instance instModule : Module ℝ (SpaceTimeWiener d T β) :=
  Function.Injective.module ℝ
    { toFun := fun f : SpaceTimeWiener d T β ↦ (f : Torus d × Set.Icc (0 : ℝ) T → ℝ),
      map_zero' := coe_zero, map_add' := coe_add } DFunLike.coe_injective coe_smul

/-- The space-time Wiener norm
$\|f\|_{\mathcal{B}_\beta} = \sum_{k \in \mathbb{Z}^d} \sup_{t \in [0, T]}
e^{\beta |k|} |\hat{f}_k(t)|$. -/
instance instNorm : Norm (SpaceTimeWiener d T β) where
  norm f :=
    ∑' k : Fin d → ℤ, Real.exp (β * freqNorm k) * ‖spaceTimeFourierCoeff f.toContinuousMap k‖

theorem norm_def (f : SpaceTimeWiener d T β) :
    ‖f‖ = ∑' k : Fin d → ℤ,
      Real.exp (β * freqNorm k) * ‖spaceTimeFourierCoeff f.toContinuousMap k‖ := by rfl
theorem exp_mul_norm_fourierCoeff_le_norm (f : SpaceTimeWiener d T β) (k : Fin d → ℤ) :
    Real.exp (β * freqNorm k) * ‖spaceTimeFourierCoeff f.toContinuousMap k‖ ≤ ‖f‖ :=
  f.summable_fourierCoeff.le_tsum k fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)

theorem normedSpaceCore : NormedSpace.Core ℝ (SpaceTimeWiener d T β) where
  norm_nonneg _ := tsum_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  norm_smul c f := by
    rw [norm_def, norm_def, Real.norm_eq_abs, ← f.summable_fourierCoeff.tsum_mul_left |c|]
    congr 1 with k
    rw [toContinuousMap_smul, spaceTimeFourierCoeff_smul, norm_smul, Real.norm_eq_abs]; ring
  norm_triangle f g := by
    rw [norm_def, norm_def, norm_def, ← f.summable_fourierCoeff.tsum_add g.summable_fourierCoeff]
    refine (f + g).summable_fourierCoeff.tsum_le_tsum (fun k ↦ ?_)
      (f.summable_fourierCoeff.add g.summable_fourierCoeff)
    rw [toContinuousMap_add, spaceTimeFourierCoeff_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)
  norm_eq_zero_iff f := by
    refine ⟨fun h0 ↦ ext_fourierCoeff fun k ↦ ?_, fun hf ↦ by subst hf; simp [norm_def]⟩
    have hle := exp_mul_norm_fourierCoeff_le_norm f k; rw [h0] at hle
    have heq := le_antisymm hle (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    rw [toContinuousMap_zero, spaceTimeFourierCoeff_zero]
    exact norm_eq_zero.1 ((mul_eq_zero.1 heq).resolve_left (Real.exp_ne_zero _))

instance instNormedAddCommGroup : NormedAddCommGroup (SpaceTimeWiener d T β) :=
  .ofCore normedSpaceCore
instance instNormedSpace : NormedSpace ℝ (SpaceTimeWiener d T β) := .ofCore normedSpaceCore

/-- Construct an element of `SpaceTimeWiener d T β` ($\beta \ge 0$) from Hermitian-symmetric
continuous mode functions with $\beta$-exponentially summable sup-norms. -/
def ofFourierCoeff (hβ : 0 ≤ β) (c : (Fin d → ℤ) → C(Set.Icc (0 : ℝ) T, ℂ))
    (hconj : ∀ (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T), c (-k) t = conj (c k t))
    (hsum : Summable fun k : Fin d → ℤ ↦ Real.exp (β * freqNorm k) * ‖c k‖) :
    SpaceTimeWiener d T β :=
  ⟨synthesizeSpaceTimeRealContinuous c (summable_norm_of_exp hβ hsum), hsum.congr fun k ↦ by
    rw [spaceTimeFourierCoeff_synthesizeSpaceTimeRealContinuous _ hconj k]⟩

@[simp] theorem spaceTimeFourierCoeff_ofFourierCoeff (hβ : 0 ≤ β)
    (c : (Fin d → ℤ) → C(Set.Icc (0 : ℝ) T, ℂ))
    (hconj : ∀ (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T), c (-k) t = conj (c k t))
    (hsum : Summable fun k : Fin d → ℤ ↦ Real.exp (β * freqNorm k) * ‖c k‖) (k : Fin d → ℤ) :
    spaceTimeFourierCoeff (ofFourierCoeff hβ c hconj hsum).toContinuousMap k = c k :=
  spaceTimeFourierCoeff_synthesizeSpaceTimeRealContinuous (summable_norm_of_exp hβ hsum) hconj k

/-- Spatial time slice $f(\cdot, t) \in B_\beta(\mathbb{T}^d)$ of $f \in \mathcal{B}_\beta$. -/
def slice (f : SpaceTimeWiener d T β) (t : Set.Icc (0 : ℝ) T) : WienerSpace d β where
  toContinuousMap := ⟨fun x ↦ f (x, t), f.continuous.comp (continuous_id.prodMk continuous_const)⟩
  summable_fourierCoeff := Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_left
      ((spaceTimeFourierCoeff f.toContinuousMap k).norm_coe_le_norm t) (Real.exp_nonneg _))
    f.summable_fourierCoeff

@[simp] theorem slice_apply (f : SpaceTimeWiener d T β) (t : Set.Icc (0 : ℝ) T) (x : Torus d) :
    f.slice t x = f (x, t) := by rfl
@[simp] theorem torusFourierCoeff_slice (f : SpaceTimeWiener d T β) (t : Set.Icc (0 : ℝ) T)
    (k : Fin d → ℤ) :
    torusFourierCoeff (f.slice t) k = spaceTimeFourierCoeff f.toContinuousMap k t := by rfl
theorem norm_slice_le (f : SpaceTimeWiener d T β) (t : Set.Icc (0 : ℝ) T) : ‖f.slice t‖ ≤ ‖f‖ :=
  (f.slice t).summable_exp_mul_fourierCoeff.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left
      ((spaceTimeFourierCoeff f.toContinuousMap k).norm_coe_le_norm t) (Real.exp_nonneg _))
    f.summable_fourierCoeff
theorem abs_apply_le_norm (hβ : 0 ≤ β) (f : SpaceTimeWiener d T β)
    (p : Torus d × Set.Icc (0 : ℝ) T) : |f p| ≤ ‖f‖ :=
  (WienerSpace.abs_apply_le_norm (f.slice p.2) hβ p.1).trans (norm_slice_le f p.2)
theorem norm_toContinuousMap_le (hβ : 0 ≤ β) (f : SpaceTimeWiener d T β) :
    ‖f.toContinuousMap‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).2 (abs_apply_le_norm hβ f)

private lemma exp_neg_mul_exp (x : ℝ) (z : ℂ) :
    (Real.exp (-x) : ℂ) * ((Real.exp x : ℂ) * z) = z := by
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]

private def toWeightedLpEquiv (hβ : 0 ≤ β) :
    SpaceTimeWiener d T β ≃ₗᵢ[ℝ] hermitianSpaceTimeLpSubspace d T 1 where
  toFun f :=
    ⟨⟨fun k ↦ Real.exp (β * freqNorm k) • spaceTimeFourierCoeff f.toContinuousMap k, by
        change Memℓp _ 1; rw [memℓp_gen_iff (by norm_num)]
        exact f.summable_fourierCoeff.congr fun k ↦ by
          rw [ENNReal.toReal_one, Real.rpow_one, norm_smul,
            Real.norm_of_nonneg (Real.exp_nonneg _)]⟩,
      fun k t ↦ by
        change (Real.exp (β * freqNorm (-k)) : ℂ) *
            spaceTimeFourierCoeff f.toContinuousMap (-k) t =
          conj ((Real.exp (β * freqNorm k) : ℂ) * spaceTimeFourierCoeff f.toContinuousMap k t)
        rw [freqNorm_neg, spaceTimeFourierCoeff_neg_freq, map_mul, conj_ofReal]⟩
  invFun c :=
    have hc_sum : Summable fun k : Fin d → ℤ ↦ ‖c.1 k‖ := by
      simpa using (lp.memℓp c.1).summable (by norm_num)
    ofFourierCoeff hβ (fun k ↦ Real.exp (-(β * freqNorm k)) • c.1 k)
      (fun k t ↦ by
        change (Real.exp (-(β * freqNorm (-k))) : ℂ) * c.1 (-k) t =
          conj ((Real.exp (-(β * freqNorm k)) : ℂ) * c.1 k t)
        rw [freqNorm_neg, c.2 k t, map_mul, conj_ofReal])
      (hc_sum.congr fun k ↦ by
        simp only [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, one_mul])
  map_add' f g := by
    ext k t; change (Real.exp _ : ℂ) * spaceTimeFourierCoeff (f + g).toContinuousMap k t = _
    rw [toContinuousMap_add, spaceTimeFourierCoeff_add, ContinuousMap.add_apply, mul_add]; rfl
  map_smul' r f := by
    ext k t
    change (Real.exp (β * freqNorm k) : ℂ) * spaceTimeFourierCoeff (r • f).toContinuousMap k t =
      (r : ℂ) * ((Real.exp (β * freqNorm k) : ℂ) * spaceTimeFourierCoeff f.toContinuousMap k t)
    rw [toContinuousMap_smul, spaceTimeFourierCoeff_smul, ContinuousMap.smul_apply,
      Complex.real_smul]; ring
  left_inv f := ext_fourierCoeff fun k ↦ by
    dsimp only; rw [spaceTimeFourierCoeff_ofFourierCoeff]; ext t
    exact exp_neg_mul_exp (β * freqNorm k) (spaceTimeFourierCoeff f.toContinuousMap k t)
  right_inv c := by
    ext k t; dsimp only
    change (Real.exp _ : ℂ) * spaceTimeFourierCoeff (ofFourierCoeff hβ _ _ _).toContinuousMap k t =
      c.1 k t
    rw [spaceTimeFourierCoeff_ofFourierCoeff]
    simpa [neg_neg] using exp_neg_mul_exp (-(β * freqNorm k)) (c.1 k t)
  norm_map' f := by
    change ‖(⟨fun k ↦ Real.exp (β * freqNorm k) • spaceTimeFourierCoeff f.toContinuousMap k, _⟩ :
      lp (fun _ : Fin d → ℤ ↦ ModeC T) 1)‖ = ‖f‖
    rw [lp.norm_eq_tsum_rpow (by norm_num), norm_def]
    simp [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]

theorem completeSpace_of_nonneg (hβ : 0 ≤ β) : CompleteSpace (SpaceTimeWiener d T β) := by
  have : CompleteSpace (hermitianSpaceTimeLpSubspace d T 1) :=
    (isClosed_hermitianSpaceTimeLpSubspace d T 1).completeSpace_coe
  exact ((toWeightedLpEquiv (d := d) (T := T) hβ).isometry.isUniformInducing.completeSpace_congr
    (toWeightedLpEquiv (d := d) (T := T) hβ).surjective).2 inferInstance
instance instCompleteSpaceZero : CompleteSpace (SpaceTimeWiener d T 0) :=
  completeSpace_of_nonneg le_rfl
instance instCompleteSpaceOfFact [hβ : Fact (0 ≤ β)] : CompleteSpace (SpaceTimeWiener d T β) :=
  completeSpace_of_nonneg hβ.out

instance instOne : One (SpaceTimeWiener d T β) where
  one := ⟨1, summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
    have hzero : spaceTimeFourierCoeff (1 : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)) k = 0 := by
      ext t; change torusFourierCoeff ((1 : WienerSpace d 0) : Torus d → ℝ) k = 0
      rw [WienerSpace.torusFourierCoeff_one, Pi.single_eq_of_ne (Finset.notMem_singleton.1 hk)]
    rw [hzero, norm_zero, mul_zero]⟩
@[simp] theorem one_apply (p : Torus d × Set.Icc (0 : ℝ) T) :
    (1 : SpaceTimeWiener d T β) p = 1 := by rfl

theorem norm_one_eq_of_nonneg (hT : 0 ≤ T) : ‖(1 : SpaceTimeWiener d T β)‖ = 1 := by
  rw [norm_def, tsum_eq_single (0 : Fin d → ℤ)]
  · have h0 : spaceTimeFourierCoeff (1 : SpaceTimeWiener d T β).toContinuousMap 0 = 1 := by
      ext t; change torusFourierCoeff ((1 : WienerSpace d 0) : Torus d → ℝ) 0 = 1
      rw [WienerSpace.torusFourierCoeff_one, Pi.single_eq_same]
    have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, Set.left_mem_Icc.2 hT⟩⟩
    rw [h0, freqNorm_zero, mul_zero, Real.exp_zero, one_mul, norm_one]
  · intro k hk
    have hzero : spaceTimeFourierCoeff (1 : SpaceTimeWiener d T β).toContinuousMap k = 0 := by
      ext t; change torusFourierCoeff ((1 : WienerSpace d 0) : Torus d → ℝ) k = 0
      rw [WienerSpace.torusFourierCoeff_one, Pi.single_eq_of_ne hk]
    rw [hzero, norm_zero, mul_zero]
instance instNormOneClassOfFact [hT : Fact (0 ≤ T)] : NormOneClass (SpaceTimeWiener d T β) where
  norm_one := norm_one_eq_of_nonneg hT.out

private lemma norm_mul_fourierCoeff_le (hβ : 0 ≤ β) (f g : SpaceTimeWiener d T β)
    (k : Fin d → ℤ) :
    ‖spaceTimeFourierCoeff (f.toContinuousMap * g.toContinuousMap) k‖ ≤
      ‖∑' j : Fin d → ℤ,
        (‖spaceTimeFourierCoeff f.toContinuousMap (k - j)‖ : ℂ) *
          (‖spaceTimeFourierCoeff g.toContinuousMap j‖ : ℂ)‖ := by
  let u : (Fin d → ℤ) → ℝ := fun n ↦ ‖spaceTimeFourierCoeff f.toContinuousMap n‖
  let v : (Fin d → ℤ) → ℝ := fun n ↦ ‖spaceTimeFourierCoeff g.toContinuousMap n‖
  have huv : Summable fun j : Fin d → ℤ ↦ u (k - j) * v j := by
    have hC := summable_convolution_mul (a := fun n ↦ (u n : ℂ)) (b := fun n ↦ (v n : ℂ))
      (by simpa [u] using f.summable_norm_fourierCoeff hβ)
      (by simpa [v] using g.summable_norm_fourierCoeff hβ) k
    exact (Complex.reCLM.summable hC).congr fun _ ↦ by simp
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ ?_
  rw [show spaceTimeFourierCoeff (f.toContinuousMap * g.toContinuousMap) k t =
      ∑' j : Fin d → ℤ, torusFourierCoeff (f.slice t) (k - j) * torusFourierCoeff (g.slice t) j
    from torusFourierCoeff_mul ((f.slice t).summable_norm_fourierCoeff hβ)
      ((g.slice t).summable_norm_fourierCoeff hβ) k]
  have hterm_le (j : Fin d → ℤ) :
      ‖torusFourierCoeff (f.slice t) (k - j) * torusFourierCoeff (g.slice t) j‖ ≤
        u (k - j) * v j := by
    rw [norm_mul]
    exact mul_le_mul ((spaceTimeFourierCoeff f.toContinuousMap (k - j)).norm_coe_le_norm t)
      ((spaceTimeFourierCoeff g.toContinuousMap j).norm_coe_le_norm t)
      (norm_nonneg _) (norm_nonneg _)
  have hnorm_t := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le huv
  have htsum_C : (∑' j : Fin d → ℤ, (u (k - j) : ℂ) * (v j : ℂ)) =
      ((∑' j : Fin d → ℤ, u (k - j) * v j : ℝ) : ℂ) := by
    simpa [Complex.ofReal_mul] using (Complex.ofRealCLM.map_tsum huv).symm
  exact (norm_tsum_le_tsum_norm hnorm_t).trans <| (hnorm_t.tsum_le_tsum hterm_le huv).trans_eq <| by
    rw [htsum_C, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]

private lemma conv_mul_fourierCoeff (hβ : 0 ≤ β) (f g : SpaceTimeWiener d T β) :
    (Summable fun k : Fin d → ℤ ↦ Real.exp (β * freqNorm k) *
      ‖∑' j : Fin d → ℤ, (‖spaceTimeFourierCoeff f.toContinuousMap (k - j)‖ : ℂ) *
        (‖spaceTimeFourierCoeff g.toContinuousMap j‖ : ℂ)‖) ∧
    (∑' k : Fin d → ℤ, Real.exp (β * freqNorm k) *
      ‖∑' j : Fin d → ℤ, (‖spaceTimeFourierCoeff f.toContinuousMap (k - j)‖ : ℂ) *
        (‖spaceTimeFourierCoeff g.toContinuousMap j‖ : ℂ)‖) ≤ ‖f‖ * ‖g‖ := by
  have hsub : ∀ k j : Fin d → ℤ, Real.exp (β * freqNorm k) ≤
      Real.exp (β * freqNorm (k - j)) * Real.exp (β * freqNorm j) := fun k j ↦ by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [freqNorm_le_sub_add k j])
  have hconv := summable_and_tsum_convolution_le_of_submultiplicative
    (w := fun k : Fin d → ℤ ↦ Real.exp (β * freqNorm k)) (fun _ ↦ Real.exp_nonneg _) hsub
    (a := fun k ↦ (‖spaceTimeFourierCoeff f.toContinuousMap k‖ : ℂ))
    (b := fun k ↦ (‖spaceTimeFourierCoeff g.toContinuousMap k‖ : ℂ))
    (by simpa using f.summable_fourierCoeff) (by simpa using g.summable_fourierCoeff)
  exact ⟨hconv.1, hconv.2.trans_eq (by simp [norm_def])⟩

/-- Pointwise multiplication in $\mathcal{B}_\beta$ for $\beta \ge 0$. -/
def mulOfNonneg (hβ : 0 ≤ β) (f g : SpaceTimeWiener d T β) : SpaceTimeWiener d T β where
  toContinuousMap := f.toContinuousMap * g.toContinuousMap
  summable_fourierCoeff := Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_left (norm_mul_fourierCoeff_le hβ f g k) (Real.exp_nonneg _))
    (conv_mul_fourierCoeff hβ f g).1

@[simp] theorem mulOfNonneg_apply (hβ : 0 ≤ β) (f g : SpaceTimeWiener d T β)
    (p : Torus d × Set.Icc (0 : ℝ) T) : mulOfNonneg hβ f g p = f p * g p := by rfl
theorem norm_mulOfNonneg_le (hβ : 0 ≤ β) (f g : SpaceTimeWiener d T β) :
    ‖mulOfNonneg hβ f g‖ ≤ ‖f‖ * ‖g‖ :=
  ((mulOfNonneg hβ f g).summable_fourierCoeff.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left (norm_mul_fourierCoeff_le hβ f g k) (Real.exp_nonneg _))
    (conv_mul_fourierCoeff hβ f g).1).trans (conv_mul_fourierCoeff hβ f g).2

instance instMulOfFact [hβ : Fact (0 ≤ β)] : Mul (SpaceTimeWiener d T β) where
  mul := mulOfNonneg hβ.out
@[simp] theorem mul_apply [Fact (0 ≤ β)] (f g : SpaceTimeWiener d T β)
    (p : Torus d × Set.Icc (0 : ℝ) T) : (f * g) p = f p * g p := by rfl
instance instCommRingOfFact [Fact (0 ≤ β)] : CommRing (SpaceTimeWiener d T β) where
  mul_assoc a b c := by ext p; exact mul_assoc (a p) (b p) (c p)
  one_mul a := by ext p; exact one_mul (a p)
  mul_one a := by ext p; exact mul_one (a p)
  left_distrib a b c := by ext p; exact mul_add (a p) (b p) (c p)
  right_distrib a b c := by ext p; exact add_mul (a p) (b p) (c p)
  mul_comm a b := by ext p; exact mul_comm (a p) (b p)
  zero_mul a := by ext p; exact zero_mul (a p)
  mul_zero a := by ext p; exact mul_zero (a p)
instance instNormedCommRingOfFact [hβ : Fact (0 ≤ β)] :
    NormedCommRing (SpaceTimeWiener d T β) where
  dist_eq _ _ := dist_eq_norm_neg_add _ _
  norm_mul_le := norm_mulOfNonneg_le hβ.out
instance instAlgebraOfFact [Fact (0 ≤ β)] : Algebra ℝ (SpaceTimeWiener d T β) :=
  Algebra.ofModule (fun r f g ↦ by ext p; exact mul_assoc r (f p) (g p))
    (fun r f g ↦ by ext p; exact mul_left_comm (f p) r (g p))
instance instNormedAlgebraOfFact [Fact (0 ≤ β)] : NormedAlgebra ℝ (SpaceTimeWiener d T β) where
  norm_smul_le r f := (normedSpaceCore.norm_smul r f).le

private def castLERaw {β β' : ℝ} (h : β ≤ β') (f : SpaceTimeWiener d T β') :
    SpaceTimeWiener d T β :=
  ⟨f.toContinuousMap, Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (freqNorm_nonneg k))) (norm_nonneg _))
    f.summable_fourierCoeff⟩
private lemma norm_castLERaw_le {β β' : ℝ} (h : β ≤ β') (f : SpaceTimeWiener d T β') :
    ‖castLERaw h f‖ ≤ ‖f‖ :=
  (castLERaw h f).summable_fourierCoeff.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (freqNorm_nonneg k))) (norm_nonneg _))
    f.summable_fourierCoeff

/-- Contractive continuous linear inclusion
$\mathcal{B}_{\beta'} \toL[\mathbb{R}] \mathcal{B}_\beta$ for $\beta \le \beta'$. -/
def castLE {β β' : ℝ} (h : β ≤ β') : SpaceTimeWiener d T β' →L[ℝ] SpaceTimeWiener d T β :=
  LinearMap.mkContinuous
    { toFun := castLERaw h, map_add' := fun _ _ ↦ by ext p; rfl,
      map_smul' := fun _ _ ↦ by ext p; rfl }
    1 fun f ↦ by simpa using norm_castLERaw_le h f

@[simp] theorem castLE_apply {β β' : ℝ} (h : β ≤ β') (f : SpaceTimeWiener d T β')
    (p : Torus d × Set.Icc (0 : ℝ) T) : castLE h f p = f p := by rfl
@[simp] theorem toContinuousMap_castLE {β β' : ℝ} (h : β ≤ β') (f : SpaceTimeWiener d T β') :
    (castLE h f).toContinuousMap = f.toContinuousMap := by rfl
@[simp] theorem slice_castLE {β β' : ℝ} (h : β ≤ β') (f : SpaceTimeWiener d T β')
    (t : Set.Icc (0 : ℝ) T) : (castLE h f).slice t = WienerSpace.castLE h (f.slice t) := by
  ext x; simp
theorem norm_castLE_le {β β' : ℝ} (h : β ≤ β') (f : SpaceTimeWiener d T β') :
    ‖castLE h f‖ ≤ ‖f‖ := norm_castLERaw_le h f
theorem castLE_injective {β β' : ℝ} (h : β ≤ β') :
    Function.Injective (castLE (d := d) (T := T) h) :=
  fun _ _ hfg ↦ ext fun p ↦ DFunLike.congr_fun hfg p

private lemma norm_fourierCoeff_timeMul_le (a : C(Set.Icc (0 : ℝ) T, ℝ))
    (f : SpaceTimeWiener d T β) (k : Fin d → ℤ) :
    ‖spaceTimeFourierCoeff
      (⟨fun p : Dom d T ↦ a p.2 * f p, (a.continuous.comp continuous_snd).mul f.continuous⟩) k‖ ≤
      ‖a‖ * ‖spaceTimeFourierCoeff f.toContinuousMap k‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg _))).2 fun t ↦ by
    change ‖torusFourierCoeff ((a t) • fun x ↦ f (x, t)) k‖ ≤ _
    rw [torusFourierCoeff_smul, norm_mul, Complex.norm_real]
    exact mul_le_mul (a.norm_coe_le_norm t)
      ((spaceTimeFourierCoeff f.toContinuousMap k).norm_coe_le_norm t)
      (norm_nonneg _) (norm_nonneg a)

/-- Multiplication of $f \in \mathcal{B}_\beta$ by a continuous purely temporal factor
$a \in C([0, T], \mathbb{R})$. -/
def timeSMul (a : C(Set.Icc (0 : ℝ) T, ℝ)) (f : SpaceTimeWiener d T β) : SpaceTimeWiener d T β where
  toContinuousMap := ⟨fun p ↦ a p.2 * f p, (a.continuous.comp continuous_snd).mul f.continuous⟩
  summable_fourierCoeff := Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (fun k ↦ (mul_le_mul_of_nonneg_left (norm_fourierCoeff_timeMul_le a f k)
      (Real.exp_nonneg _)).trans_eq (by ring))
    (f.summable_fourierCoeff.mul_left ‖a‖)

@[simp] theorem timeSMul_apply (a : C(Set.Icc (0 : ℝ) T, ℝ)) (f : SpaceTimeWiener d T β)
    (p : Torus d × Set.Icc (0 : ℝ) T) : timeSMul a f p = a p.2 * f p := by rfl
theorem spaceTimeFourierCoeff_timeSMul (a : C(Set.Icc (0 : ℝ) T, ℝ))
    (f : SpaceTimeWiener d T β) (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
    spaceTimeFourierCoeff (timeSMul a f).toContinuousMap k t =
      (a t : ℂ) * spaceTimeFourierCoeff f.toContinuousMap k t :=
  torusFourierCoeff_smul (a t) (fun x ↦ f (x, t)) k
theorem norm_timeSMul_le (a : C(Set.Icc (0 : ℝ) T, ℝ)) (f : SpaceTimeWiener d T β) :
    ‖timeSMul a f‖ ≤ ‖a‖ * ‖f‖ := by
  rw [norm_def, norm_def, ← f.summable_fourierCoeff.tsum_mul_left ‖a‖]
  exact (timeSMul a f).summable_fourierCoeff.tsum_le_tsum
    (fun k ↦ (mul_le_mul_of_nonneg_left (norm_fourierCoeff_timeMul_le a f k)
      (Real.exp_nonneg _)).trans_eq (by ring))
    (f.summable_fourierCoeff.mul_left ‖a‖)
@[simp] theorem timeSMul_zero_left (f : SpaceTimeWiener d T β) : timeSMul 0 f = 0 := by ext p; simp
@[simp] theorem timeSMul_zero_right (a : C(Set.Icc (0 : ℝ) T, ℝ)) :
    timeSMul a (0 : SpaceTimeWiener d T β) = 0 := by ext p; simp
theorem timeSMul_add_left (a₁ a₂ : C(Set.Icc (0 : ℝ) T, ℝ)) (f : SpaceTimeWiener d T β) :
    timeSMul (a₁ + a₂) f = timeSMul a₁ f + timeSMul a₂ f := by ext p; exact add_mul _ _ _
theorem timeSMul_add_right (a : C(Set.Icc (0 : ℝ) T, ℝ)) (f₁ f₂ : SpaceTimeWiener d T β) :
    timeSMul a (f₁ + f₂) = timeSMul a f₁ + timeSMul a f₂ := by ext p; exact mul_add _ _ _
theorem timeSMul_sub_left (a₁ a₂ : C(Set.Icc (0 : ℝ) T, ℝ)) (f : SpaceTimeWiener d T β) :
    timeSMul (a₁ - a₂) f = timeSMul a₁ f - timeSMul a₂ f := by ext p; exact sub_mul _ _ _
theorem timeSMul_sub_right (a : C(Set.Icc (0 : ℝ) T, ℝ)) (f₁ f₂ : SpaceTimeWiener d T β) :
    timeSMul a (f₁ - f₂) = timeSMul a f₁ - timeSMul a f₂ := by ext p; exact mul_sub _ _ _
theorem timeSMul_smul_left (r : ℝ) (a : C(Set.Icc (0 : ℝ) T, ℝ)) (f : SpaceTimeWiener d T β) :
    timeSMul (r • a) f = r • timeSMul a f := by ext p; exact mul_assoc _ _ _
theorem timeSMul_smul_right (r : ℝ) (a : C(Set.Icc (0 : ℝ) T, ℝ)) (f : SpaceTimeWiener d T β) :
    timeSMul a (r • f) = r • timeSMul a f := by ext p; exact mul_left_comm _ _ _
@[simp] theorem castLE_timeSMul {β β' : ℝ} (h : β ≤ β') (a : C(Set.Icc (0 : ℝ) T, ℝ))
    (f : SpaceTimeWiener d T β') : castLE h (timeSMul a f) = timeSMul a (castLE h f) := by
  ext p; rfl

private lemma tendsto_norm_spaceTimeFourierCoeff {f_seq : ℕ → C(Dom d T, ℝ)} {g : C(Dom d T, ℝ)}
    (hconv : Tendsto f_seq atTop (𝓝 g)) (k : Fin d → ℤ) :
    Tendsto (fun n ↦ ‖spaceTimeFourierCoeff (f_seq n) k‖) atTop
      (𝓝 ‖spaceTimeFourierCoeff g k‖) := by
  refine tendsto_norm.comp (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
  filter_upwards [Metric.tendsto_nhds.1 hconv ε hε] with n hn
  rw [dist_eq_norm, ← spaceTimeFourierCoeff_sub]
  exact (norm_spaceTimeFourierCoeff_le (f_seq n - g) k).trans_lt (by rwa [← dist_eq_norm])

private lemma finset_sum_fourierCoeff_limit_le {f_seq : ℕ → SpaceTimeWiener d T β} {M : ℝ}
    {g : C(Dom d T, ℝ)} (hbound : ∀ n, ‖f_seq n‖ ≤ M)
    (hconv : Tendsto (fun n ↦ (f_seq n).toContinuousMap) atTop (𝓝 g)) (s : Finset (Fin d → ℤ)) :
    (∑ k ∈ s, Real.exp (β * freqNorm k) * ‖spaceTimeFourierCoeff g k‖) ≤ M :=
  le_of_tendsto (tendsto_finset_sum_nat s fun k _ ↦
    (tendsto_norm_spaceTimeFourierCoeff hconv k).const_mul (Real.exp (β * freqNorm k))) <|
    Filter.Eventually.of_forall fun n ↦ ((f_seq n).summable_fourierCoeff.sum_le_tsum s fun _ _ ↦
      mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)).trans (hbound n)

/-- Construct an element of `SpaceTimeWiener d T β` from the uniform limit $g$ of a norm-bounded
sequence in $\mathcal{B}_\beta$. -/
def ofUniformLimit {f_seq : ℕ → SpaceTimeWiener d T β} {M : ℝ}
    {g : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)} (hbound : ∀ n, ‖f_seq n‖ ≤ M)
    (hconv : Tendsto (fun n ↦ (f_seq n).toContinuousMap) atTop (𝓝 g)) : SpaceTimeWiener d T β :=
  ⟨g, summable_of_sum_le (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (finset_sum_fourierCoeff_limit_le hbound hconv)⟩

@[simp] theorem toContinuousMap_ofUniformLimit {f_seq : ℕ → SpaceTimeWiener d T β} {M : ℝ}
    {g : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)} (hbound : ∀ n, ‖f_seq n‖ ≤ M)
    (hconv : Tendsto (fun n ↦ (f_seq n).toContinuousMap) atTop (𝓝 g)) :
    (ofUniformLimit hbound hconv).toContinuousMap = g := by rfl
@[simp] theorem ofUniformLimit_apply {f_seq : ℕ → SpaceTimeWiener d T β} {M : ℝ}
    {g : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)} (hbound : ∀ n, ‖f_seq n‖ ≤ M)
    (hconv : Tendsto (fun n ↦ (f_seq n).toContinuousMap) atTop (𝓝 g))
    (p : Torus d × Set.Icc (0 : ℝ) T) : ofUniformLimit hbound hconv p = g p := by rfl
theorem norm_ofUniformLimit_le {f_seq : ℕ → SpaceTimeWiener d T β} {M : ℝ}
    {g : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)} (hbound : ∀ n, ‖f_seq n‖ ≤ M)
    (hconv : Tendsto (fun n ↦ (f_seq n).toContinuousMap) atTop (𝓝 g)) :
    ‖ofUniformLimit hbound hconv‖ ≤ M :=
  Real.tsum_le_of_sum_le (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (finset_sum_fourierCoeff_limit_le hbound hconv)

private def freqBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

private lemma le_freqNorm_of_not_mem_freqBox {d N : ℕ} {k : Fin d → ℤ}
    (hk : k ∉ freqBox d N) : (N : ℝ) ≤ freqNorm k := by
  simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc] at hk; push Not at hk
  obtain ⟨i, hi⟩ := hk
  have habs : (N : ℤ) < |k i| := by
    rcases lt_or_ge (k i) (-(N : ℤ)) with hlt | hge
    · exact (by omega : (N : ℤ) < -k i).trans_le (neg_le_abs (k i))
    · exact (hi hge).trans_le (le_abs_self (k i))
  exact (by exact_mod_cast habs.le : (N : ℝ) ≤ |(k i : ℝ)|).trans (abs_coord_le_freqNorm k i)

private lemma norm_castLE_zero_le_box (hβ : 0 ≤ β) (δ : SpaceTimeWiener d T β) (N : ℕ) :
    ‖castLE hβ δ‖ ≤
      ((freqBox d N).card : ℝ) * ‖δ.toContinuousMap‖ + Real.exp (-β * (N : ℝ)) * ‖δ‖ := by
  let S := freqBox d N
  let low : (Fin d → ℤ) → ℝ := fun k ↦ if k ∈ S then ‖δ.toContinuousMap‖ else 0
  let high : (Fin d → ℤ) → ℝ := fun k ↦
    Real.exp (-β * (N : ℝ)) *
      (Real.exp (β * freqNorm k) * ‖spaceTimeFourierCoeff δ.toContinuousMap k‖)
  have hlow_sum : Summable low :=
    summable_of_ne_finset_zero (s := S) fun k hk ↦ ite_eq_right_iff.2 fun h ↦ absurd h hk
  have hhigh_sum : Summable high := δ.summable_fourierCoeff.mul_left (Real.exp (-β * (N : ℝ)))
  have hpoint (k : Fin d → ℤ) :
      Real.exp (0 * freqNorm k) * ‖spaceTimeFourierCoeff (castLE hβ δ).toContinuousMap k‖ ≤
        low k + high k := by
    rw [zero_mul, Real.exp_zero, one_mul, toContinuousMap_castLE]
    dsimp only [low, high]; split_ifs with hk
    · exact (norm_spaceTimeFourierCoeff_le δ.toContinuousMap k).trans (le_add_of_nonneg_right
        (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))))
    · rw [zero_add]
      have hN := le_freqNorm_of_not_mem_freqBox hk
      have hexp : 1 ≤ Real.exp (-β * (N : ℝ)) * Real.exp (β * freqNorm k) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      simpa only [one_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hexp (norm_nonneg (spaceTimeFourierCoeff δ.toContinuousMap k))
  calc ‖castLE hβ δ‖
      ≤ ∑' k : Fin d → ℤ, (low k + high k) :=
        (castLE hβ δ).summable_fourierCoeff.tsum_le_tsum hpoint (hlow_sum.add hhigh_sum)
    _ = (∑' k : Fin d → ℤ, low k) + ∑' k : Fin d → ℤ, high k := hlow_sum.tsum_add hhigh_sum
    _ = ((S.card : ℝ) * ‖δ.toContinuousMap‖) + Real.exp (-β * (N : ℝ)) * ‖δ‖ := by
        congr 1
        · dsimp only [low]
          rw [tsum_eq_sum (s := S) fun k hk ↦ ite_eq_right_iff.2 fun h ↦ absurd h hk]; simp
        · exact δ.summable_fourierCoeff.tsum_mul_left (Real.exp (-β * (N : ℝ)))

/-- Any sequence bounded in $\mathcal{B}_\beta$ ($\beta > 0$) that converges uniformly on
$\mathbb{T}^d \times [0, T]$ converges in the $\mathcal{B}_0$ norm to its limit. -/
theorem tendsto_castLE_ofUniformLimit (hβ : 0 < β) {f_seq : ℕ → SpaceTimeWiener d T β} {M : ℝ}
    {g : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)} (hbound : ∀ n, ‖f_seq n‖ ≤ M)
    (hconv : Tendsto (fun n ↦ (f_seq n).toContinuousMap) atTop (𝓝 g)) :
    Tendsto (fun n ↦ castLE hβ.le (f_seq n)) atTop
      (𝓝 (castLE hβ.le (ofUniformLimit hbound hconv))) := by
  set gW := ofUniformLimit hbound hconv
  have hM0 : 0 ≤ M := (norm_nonneg (f_seq 0)).trans (hbound 0)
  rw [Metric.tendsto_atTop]; intro ε hε
  have htail0 := (Real.tendsto_exp_atBot.comp
    ((Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).const_mul_atBot
      hβ)).mul_const (2 * M)
  rw [zero_mul] at htail0
  have htail : Tendsto (fun N : ℕ ↦ Real.exp (-β * (N : ℝ)) * (2 * M)) atTop (𝓝 0) :=
    htail0.congr fun N ↦ by dsimp only [Function.comp_apply]; ring_nf
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htail (ε / 2) (half_pos hε)
  have htailN : Real.exp (-β * (N : ℝ)) * (2 * M) < ε / 2 := by
    have h1 := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  let Cbox : ℝ := (freqBox d N).card + 1
  have hCbox : 0 < Cbox := by positivity
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hconv ((ε / 2) / Cbox) (div_pos (half_pos hε) hCbox)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub]
  have hδ_norm : ‖f_seq n - gW‖ ≤ 2 * M :=
    (norm_sub_le _ _).trans (by linarith [hbound n, norm_ofUniformLimit_le hbound hconv])
  have hlow : ((freqBox d N).card : ℝ) * ‖(f_seq n - gW).toContinuousMap‖ < ε / 2 := by
    have hdist : ‖(f_seq n - gW).toContinuousMap‖ < (ε / 2) / Cbox := by
      simpa [dist_eq_norm, gW] using hn₀ n hn
    calc ((freqBox d N).card : ℝ) * ‖(f_seq n - gW).toContinuousMap‖
        ≤ Cbox * ‖(f_seq n - gW).toContinuousMap‖ :=
          mul_le_mul_of_nonneg_right (by dsimp only [Cbox]; linarith) (norm_nonneg _)
      _ < Cbox * ((ε / 2) / Cbox) := mul_lt_mul_of_pos_left hdist hCbox
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hCbox.ne'
  exact (norm_castLE_zero_le_box hβ.le (f_seq n - gW) N).trans_lt <|
    (add_le_add_right (mul_le_mul_of_nonneg_left hδ_norm (Real.exp_nonneg _)) _).trans_lt
      ((add_lt_add hlow htailN).trans_eq (add_halves ε))

end SpaceTimeWiener

/-! ### 2. Vector-Valued Space-Time Wiener Space $(\mathcal{B}_\beta)^d$ -/

/-- The $d$-component vector-valued space-time Wiener space $(\mathcal{B}_\beta)^d$ equipped with
the $\ell^1$ product norm. -/
abbrev VecSpaceTimeWiener (d : ℕ) (T : ℝ) (β : ℝ) : Type :=
  PiLp 1 fun _ : Fin d ↦ SpaceTimeWiener d T β

namespace VecSpaceTimeWiener
variable {d : ℕ} {T β : ℝ}

/-- Construct an element of `VecSpaceTimeWiener d T β` from its coordinate functions. -/
def ofFn (f : Fin d → SpaceTimeWiener d T β) : VecSpaceTimeWiener d T β := WithLp.toLp 1 f

@[simp] theorem ofFn_apply (f : Fin d → SpaceTimeWiener d T β) (i : Fin d) :
    ofFn f i = f i := by rfl
theorem norm_eq_sum (v : VecSpaceTimeWiener d T β) : ‖v‖ = ∑ i : Fin d, ‖v i‖ :=
  PiLp.norm_eq_of_L1 v
theorem norm_apply_le (v : VecSpaceTimeWiener d T β) (i : Fin d) : ‖v i‖ ≤ ‖v‖ := by
  rw [norm_eq_sum]; exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (v j)) (Finset.mem_univ i)
theorem completeSpace_of_nonneg (hβ : 0 ≤ β) : CompleteSpace (VecSpaceTimeWiener d T β) := by
  have : Fact (0 ≤ β) := ⟨hβ⟩; infer_instance

/-- Contractive coordinatewise inclusion
$(\mathcal{B}_{\beta'})^d \toL[\mathbb{R}] (\mathcal{B}_\beta)^d$ for $\beta \le \beta'$. -/
def castLE {β β' : ℝ} (h : β ≤ β') : VecSpaceTimeWiener d T β' →L[ℝ] VecSpaceTimeWiener d T β :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ofFn fun i ↦ SpaceTimeWiener.castLE h (v i),
      map_add' := fun _ _ ↦ by ext i p; simp, map_smul' := fun _ _ ↦ by ext i p; simp }
    1 fun v ↦ by
      rw [one_mul, norm_eq_sum, norm_eq_sum]
      exact Finset.sum_le_sum fun i _ ↦ SpaceTimeWiener.norm_castLE_le h (v i)

@[simp] theorem castLE_apply {β β' : ℝ} (h : β ≤ β') (v : VecSpaceTimeWiener d T β') (i : Fin d) :
    castLE h v i = SpaceTimeWiener.castLE h (v i) := by rfl
theorem norm_castLE_le {β β' : ℝ} (h : β ≤ β') (v : VecSpaceTimeWiener d T β') :
    ‖castLE h v‖ ≤ ‖v‖ := by
  rw [norm_eq_sum, norm_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ SpaceTimeWiener.norm_castLE_le h (v i)
theorem castLE_injective {β β' : ℝ} (h : β ≤ β') :
    Function.Injective (castLE (d := d) (T := T) h) := fun u v huv ↦ by
  ext i p; exact DFunLike.congr_fun (congr_arg (fun w ↦ w i) huv : castLE h u i = castLE h v i) p

/-- Coordinatewise multiplication of $v \in (\mathcal{B}_\beta)^d$ by
$a \in C([0, T], \mathbb{R})$. -/
def timeSMul (a : C(Set.Icc (0 : ℝ) T, ℝ)) (v : VecSpaceTimeWiener d T β) :
    VecSpaceTimeWiener d T β := ofFn fun i ↦ SpaceTimeWiener.timeSMul a (v i)

@[simp] theorem timeSMul_apply (a : C(Set.Icc (0 : ℝ) T, ℝ)) (v : VecSpaceTimeWiener d T β)
    (i : Fin d) : timeSMul a v i = SpaceTimeWiener.timeSMul a (v i) := by rfl
theorem norm_timeSMul_le (a : C(Set.Icc (0 : ℝ) T, ℝ)) (v : VecSpaceTimeWiener d T β) :
    ‖timeSMul a v‖ ≤ ‖a‖ * ‖v‖ := by
  rw [norm_eq_sum, norm_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ SpaceTimeWiener.norm_timeSMul_le a (v i)
@[simp] theorem timeSMul_zero_left (v : VecSpaceTimeWiener d T β) : timeSMul 0 v = 0 := by
  ext i p; simp
@[simp] theorem timeSMul_zero_right (a : C(Set.Icc (0 : ℝ) T, ℝ)) :
    timeSMul a (0 : VecSpaceTimeWiener d T β) = 0 := by ext i p; simp
theorem timeSMul_add_left (a₁ a₂ : C(Set.Icc (0 : ℝ) T, ℝ)) (v : VecSpaceTimeWiener d T β) :
    timeSMul (a₁ + a₂) v = timeSMul a₁ v + timeSMul a₂ v := by
  ext i p; simp [SpaceTimeWiener.timeSMul_add_left]
theorem timeSMul_add_right (a : C(Set.Icc (0 : ℝ) T, ℝ)) (v₁ v₂ : VecSpaceTimeWiener d T β) :
    timeSMul a (v₁ + v₂) = timeSMul a v₁ + timeSMul a v₂ := by
  ext i p; simp [SpaceTimeWiener.timeSMul_add_right]
theorem timeSMul_sub_left (a₁ a₂ : C(Set.Icc (0 : ℝ) T, ℝ)) (v : VecSpaceTimeWiener d T β) :
    timeSMul (a₁ - a₂) v = timeSMul a₁ v - timeSMul a₂ v := by
  ext i p; simp [SpaceTimeWiener.timeSMul_sub_left]
theorem timeSMul_sub_right (a : C(Set.Icc (0 : ℝ) T, ℝ)) (v₁ v₂ : VecSpaceTimeWiener d T β) :
    timeSMul a (v₁ - v₂) = timeSMul a v₁ - timeSMul a v₂ := by
  ext i p; simp [SpaceTimeWiener.timeSMul_sub_right]
theorem timeSMul_smul_left (r : ℝ) (a : C(Set.Icc (0 : ℝ) T, ℝ)) (v : VecSpaceTimeWiener d T β) :
    timeSMul (r • a) v = r • timeSMul a v := by ext i p; simp [SpaceTimeWiener.timeSMul_smul_left]
theorem timeSMul_smul_right (r : ℝ) (a : C(Set.Icc (0 : ℝ) T, ℝ)) (v : VecSpaceTimeWiener d T β) :
    timeSMul a (r • v) = r • timeSMul a v := by ext i p; simp [SpaceTimeWiener.timeSMul_smul_right]
@[simp] theorem castLE_timeSMul {β β' : ℝ} (h : β ≤ β') (a : C(Set.Icc (0 : ℝ) T, ℝ))
    (v : VecSpaceTimeWiener d T β') : castLE h (timeSMul a v) = timeSMul a (castLE h v) := by
  ext i p; rfl

/-- Squared Euclidean norm $|v|^2 = \sum_{i=1}^d v_i^2 \in \mathcal{B}_\beta$ ($\beta \ge 0$). -/
def normSq (hβ : 0 ≤ β) (v : VecSpaceTimeWiener d T β) : SpaceTimeWiener d T β :=
  ∑ i : Fin d, SpaceTimeWiener.mulOfNonneg hβ (v i) (v i)

@[simp] theorem normSq_apply (hβ : 0 ≤ β) (v : VecSpaceTimeWiener d T β)
    (p : Torus d × Set.Icc (0 : ℝ) T) : normSq hβ v p = ∑ i : Fin d, (v i p) ^ 2 := by
  have : Fact (0 ≤ β) := ⟨hβ⟩
  change (∑ i : Fin d, v i * v i) p = _
  have heval : ∀ (s : Finset (Fin d)) (f : Fin d → SpaceTimeWiener d T β),
      (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := fun s f ↦ by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, SpaceTimeWiener.add_apply, ih]
  rw [heval]; exact Finset.sum_congr rfl fun i _ ↦ by rw [SpaceTimeWiener.mul_apply, sq]

theorem castLE_normSq {β β' : ℝ} (hβ : 0 ≤ β) (h : β ≤ β') (v : VecSpaceTimeWiener d T β') :
    SpaceTimeWiener.castLE h (normSq (hβ.trans h) v) = normSq hβ (castLE h v) := by
  ext p; simp [normSq_apply]

theorem norm_normSq_le (hβ : 0 ≤ β) (v : VecSpaceTimeWiener d T β) :
    ‖normSq hβ v‖ ≤ ‖v‖ ^ 2 := by
  calc ‖normSq hβ v‖
      ≤ ∑ i : Fin d, ‖SpaceTimeWiener.mulOfNonneg hβ (v i) (v i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ‖v i‖ * ‖v i‖ :=
        Finset.sum_le_sum fun i _ ↦ SpaceTimeWiener.norm_mulOfNonneg_le hβ (v i) (v i)
    _ ≤ ∑ i : Fin d, ‖v i‖ * ‖v‖ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (norm_apply_le v i) (norm_nonneg _)
    _ = ‖v‖ ^ 2 := by rw [← Finset.sum_mul, ← norm_eq_sum, sq]

theorem norm_normSq_sub_le (hβ : 0 ≤ β) (v₁ v₂ : VecSpaceTimeWiener d T β) :
    ‖normSq hβ v₁ - normSq hβ v₂‖ ≤ ‖v₁ - v₂‖ * (‖v₁‖ + ‖v₂‖) := by
  have hsub : normSq hβ v₁ - normSq hβ v₂ =
      ∑ i : Fin d, SpaceTimeWiener.mulOfNonneg hβ (v₁ i - v₂ i) (v₁ i + v₂ i) := by
    rw [normSq, normSq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ext p; simp; ring
  rw [hsub]
  calc ‖∑ i : Fin d, SpaceTimeWiener.mulOfNonneg hβ (v₁ i - v₂ i) (v₁ i + v₂ i)‖
      ≤ ∑ i : Fin d, ‖v₁ i - v₂ i‖ * ‖v₁ i + v₂ i‖ :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
          SpaceTimeWiener.norm_mulOfNonneg_le hβ (v₁ i - v₂ i) (v₁ i + v₂ i)
    _ ≤ ∑ i : Fin d, ‖(v₁ - v₂) i‖ * (‖v₁‖ + ‖v₂‖) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add (norm_apply_le v₁ i) (norm_apply_le v₂ i)))
          (norm_nonneg _)
    _ = ‖v₁ - v₂‖ * (‖v₁‖ + ‖v₂‖) := by rw [← Finset.sum_mul, ← norm_eq_sum]

/-- Componentwise construction of an element of `VecSpaceTimeWiener d T β` from the uniform limits
of a norm-bounded sequence in $(\mathcal{B}_\beta)^d$. -/
def ofUniformLimit {v_seq : ℕ → VecSpaceTimeWiener d T β} {M : ℝ}
    {g : Fin d → C(Torus d × Set.Icc (0 : ℝ) T, ℝ)} (hbound : ∀ n, ‖v_seq n‖ ≤ M)
    (hconv : ∀ i : Fin d, Tendsto (fun n ↦ (v_seq n i).toContinuousMap) atTop (𝓝 (g i))) :
    VecSpaceTimeWiener d T β :=
  ofFn fun i ↦ SpaceTimeWiener.ofUniformLimit
    (fun n ↦ (norm_apply_le (v_seq n) i).trans (hbound n)) (hconv i)

@[simp] theorem toContinuousMap_ofUniformLimit {v_seq : ℕ → VecSpaceTimeWiener d T β} {M : ℝ}
    {g : Fin d → C(Torus d × Set.Icc (0 : ℝ) T, ℝ)} (hbound : ∀ n, ‖v_seq n‖ ≤ M)
    (hconv : ∀ i : Fin d, Tendsto (fun n ↦ (v_seq n i).toContinuousMap) atTop (𝓝 (g i)))
    (i : Fin d) : (ofUniformLimit hbound hconv i).toContinuousMap = g i := by rfl

theorem norm_ofUniformLimit_le {v_seq : ℕ → VecSpaceTimeWiener d T β} {M : ℝ}
    {g : Fin d → C(Torus d × Set.Icc (0 : ℝ) T, ℝ)} (hbound : ∀ n, ‖v_seq n‖ ≤ M)
    (hconv : ∀ i : Fin d, Tendsto (fun n ↦ (v_seq n i).toContinuousMap) atTop (𝓝 (g i))) :
    ‖ofUniformLimit hbound hconv‖ ≤ M := by
  set vLim := ofUniformLimit hbound hconv
  rw [norm_eq_sum]; simp_rw [SpaceTimeWiener.norm_def]
  rw [(Summable.tsum_finsetSum fun i _ ↦ (vLim i).summable_fourierCoeff).symm]
  refine Real.tsum_le_of_sum_le
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    fun s ↦ ?_
  have hlim := tendsto_finset_sum_nat s fun k _ ↦ tendsto_finset_sum_nat Finset.univ fun i _ ↦
    (SpaceTimeWiener.tendsto_norm_spaceTimeFourierCoeff (hconv i) k).const_mul
      (Real.exp (β * freqNorm k))
  refine le_of_tendsto hlim <| Filter.Eventually.of_forall fun n ↦ ?_
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun i _ ↦
    (v_seq n i).summable_fourierCoeff.sum_le_tsum s fun _ _ ↦
      mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)).trans
    ((norm_eq_sum (v_seq n)).symm.le.trans (hbound n))

/-- Componentwise $\mathcal{B}_0$ convergence of a norm-bounded sequence in $(\mathcal{B}_\beta)^d$
($\beta > 0$) whose coordinates converge uniformly on $\mathbb{T}^d \times [0, T]$. -/
theorem tendsto_castLE_ofUniformLimit (hβ : 0 < β) {v_seq : ℕ → VecSpaceTimeWiener d T β} {M : ℝ}
    {g : Fin d → C(Torus d × Set.Icc (0 : ℝ) T, ℝ)} (hbound : ∀ n, ‖v_seq n‖ ≤ M)
    (hconv : ∀ i : Fin d, Tendsto (fun n ↦ (v_seq n i).toContinuousMap) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ castLE hβ.le (v_seq n)) atTop
      (𝓝 (castLE hβ.le (ofUniformLimit hbound hconv))) := by
  set vLim := ofUniformLimit hbound hconv
  have hcoord (i : Fin d) :=
    tendsto_iff_norm_sub_tendsto_zero.1 <| SpaceTimeWiener.tendsto_castLE_ofUniformLimit hβ
      (fun n ↦ (norm_apply_le (v_seq n) i).trans (hbound n)) (hconv i)
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hsum0 := tendsto_finset_sum_nat Finset.univ fun i _ ↦ hcoord i
  rw [Finset.sum_const_zero] at hsum0
  exact hsum0.congr fun n ↦ (norm_eq_sum (castLE hβ.le (v_seq n) - castLE hβ.le vLim)).symm

end VecSpaceTimeWiener

/-! ### 3. Space-Time Pseudomeasures $\mathcal{PM}^\alpha$, Product Bound, and Spatial Pairing -/

/-- Continuous parabolic exponential weight $t \mapsto e^{\alpha t |k|}$ on $[0, T]$. -/
def spaceTimePMWeight {d : ℕ} {T : ℝ} (α : ℝ) (k : Fin d → ℤ) : C(Set.Icc (0 : ℝ) T, ℂ) where
  toFun t := (Real.exp (α * (t : ℝ) * freqNorm k) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp <| Real.continuous_exp.comp <|
    (continuous_const.mul continuous_subtype_val).mul continuous_const

@[simp] theorem spaceTimePMWeight_apply {d : ℕ} {T : ℝ} (α : ℝ) (k : Fin d → ℤ)
    (t : Set.Icc (0 : ℝ) T) :
    spaceTimePMWeight α k t = (Real.exp (α * (t : ℝ) * freqNorm k) : ℂ) := by rfl

/-- The parabolic space-time pseudomeasure space $\mathcal{PM}^\alpha$ on
$\mathbb{T}^d \times [0, T]$. -/
structure SpaceTimePseudomeasure (d : ℕ) (T : ℝ) (α : ℝ) where
  /-- Time-continuous formal Fourier coefficients $(\hat{\mu}_k)_{k \in \mathbb{Z}^d}$. -/
  coeff : (Fin d → ℤ) → C(Set.Icc (0 : ℝ) T, ℂ)
  /-- Reality (Hermitian symmetry) condition $\hat{\mu}_{-k}(t) = \overline{\hat{\mu}_k(t)}$. -/
  conj_coeff : ∀ (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T), coeff (-k) t = conj (coeff k t)
  /-- Uniform boundedness of the weighted continuous mode functions over $k \in \mathbb{Z}^d$. -/
  bdd_coeff : BddAbove (Set.range fun k : Fin d → ℤ ↦ ‖spaceTimePMWeight α k * coeff k‖)

namespace SpaceTimePseudomeasure
variable {d : ℕ} {T α : ℝ}

private abbrev ModeC (T : ℝ) := C(Set.Icc (0 : ℝ) T, ℂ)

/-- The $\alpha$-weighted continuous mode $t \mapsto e^{\alpha t |k|} \hat{\mu}_k(t)$. -/
def weightedCoeff (μ : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ) :
    C(Set.Icc (0 : ℝ) T, ℂ) := spaceTimePMWeight α k * μ.coeff k

@[simp] theorem weightedCoeff_apply (μ : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ)
    (t : Set.Icc (0 : ℝ) T) :
    μ.weightedCoeff k t = (Real.exp (α * (t : ℝ) * freqNorm k) : ℂ) * μ.coeff k t := by rfl
theorem norm_weightedCoeff_apply (μ : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ)
    (t : Set.Icc (0 : ℝ) T) :
    ‖μ.weightedCoeff k t‖ = Real.exp (α * (t : ℝ) * freqNorm k) * ‖μ.coeff k t‖ := by
  rw [weightedCoeff_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
private lemma bdd_weightedCoeff (μ : SpaceTimePseudomeasure d T α) :
    BddAbove (Set.range fun k : Fin d → ℤ ↦ ‖μ.weightedCoeff k‖) := μ.bdd_coeff

/-- Construct a `SpaceTimePseudomeasure` from a uniform pointwise bound $C \ge 0$. -/
def ofPointwiseBound (coeff : (Fin d → ℤ) → C(Set.Icc (0 : ℝ) T, ℂ))
    (hconj : ∀ (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T), coeff (-k) t = conj (coeff k t))
    {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T),
      Real.exp (α * (t : ℝ) * freqNorm k) * ‖coeff k t‖ ≤ C) :
    SpaceTimePseudomeasure d T α where
  coeff := coeff
  conj_coeff := hconj
  bdd_coeff := ⟨C, by
    rintro _ ⟨k, rfl⟩; refine (ContinuousMap.norm_le _ hC).2 fun t ↦ ?_
    rw [ContinuousMap.mul_apply, spaceTimePMWeight_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hbdd k t⟩

@[simp] theorem ofPointwiseBound_coeff (coeff : (Fin d → ℤ) → C(Set.Icc (0 : ℝ) T, ℂ))
    (hconj : ∀ (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T), coeff (-k) t = conj (coeff k t))
    {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T),
      Real.exp (α * (t : ℝ) * freqNorm k) * ‖coeff k t‖ ≤ C) (k : Fin d → ℤ) :
    (ofPointwiseBound coeff hconj hC hbdd).coeff k = coeff k := by rfl

@[ext] theorem ext {μ₁ μ₂ : SpaceTimePseudomeasure d T α} (h : ∀ k, μ₁.coeff k = μ₂.coeff k) :
    μ₁ = μ₂ := by cases μ₁; cases μ₂; congr 1; exact funext h
theorem coeff_injective : Function.Injective (coeff (d := d) (T := T) (α := α)) :=
  fun _ _ h ↦ ext (congr_fun h)

instance instZero : Zero (SpaceTimePseudomeasure d T α) where
  zero := ⟨0, fun _ _ ↦ by simp, ⟨0, by rintro _ ⟨k, rfl⟩; simp⟩⟩
@[simp] theorem zero_coeff (k : Fin d → ℤ) : (0 : SpaceTimePseudomeasure d T α).coeff k = 0 := by
  rfl
theorem coeff_zero : (0 : SpaceTimePseudomeasure d T α).coeff = 0 := by rfl
instance instAdd : Add (SpaceTimePseudomeasure d T α) where
  add μ₁ μ₂ := ⟨μ₁.coeff + μ₂.coeff, fun k t ↦ by simp [μ₁.conj_coeff k t, μ₂.conj_coeff k t], by
    rcases μ₁.bdd_coeff with ⟨C₁, hC₁⟩; rcases μ₂.bdd_coeff with ⟨C₂, hC₂⟩
    refine ⟨C₁ + C₂, ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only [Pi.add_apply]; rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hC₁ ⟨k, rfl⟩) (hC₂ ⟨k, rfl⟩))⟩
@[simp] theorem add_coeff (μ₁ μ₂ : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ) :
    (μ₁ + μ₂).coeff k = μ₁.coeff k + μ₂.coeff k := by rfl
theorem coeff_add (μ₁ μ₂ : SpaceTimePseudomeasure d T α) :
    (μ₁ + μ₂).coeff = μ₁.coeff + μ₂.coeff := by rfl
instance instNeg : Neg (SpaceTimePseudomeasure d T α) where
  neg μ := ⟨-μ.coeff, fun k t ↦ by simp [μ.conj_coeff k t], by
    rcases μ.bdd_coeff with ⟨C, hC⟩; refine ⟨C, ?_⟩; rintro _ ⟨k, rfl⟩; simpa using hC ⟨k, rfl⟩⟩
@[simp] theorem neg_coeff (μ : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ) :
    (-μ).coeff k = -μ.coeff k := by rfl
theorem coeff_neg (μ : SpaceTimePseudomeasure d T α) : (-μ).coeff = -μ.coeff := by rfl
instance instSub : Sub (SpaceTimePseudomeasure d T α) where sub μ₁ μ₂ := μ₁ + -μ₂
@[simp] theorem sub_coeff (μ₁ μ₂ : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ) :
    (μ₁ - μ₂).coeff k = μ₁.coeff k - μ₂.coeff k := (sub_eq_add_neg (μ₁.coeff k) (μ₂.coeff k)).symm
theorem coeff_sub (μ₁ μ₂ : SpaceTimePseudomeasure d T α) :
    (μ₁ - μ₂).coeff = μ₁.coeff - μ₂.coeff := by
  ext k t; exact DFunLike.congr_fun (sub_coeff μ₁ μ₂ k) t
instance instSMulReal : SMul ℝ (SpaceTimePseudomeasure d T α) where
  smul c μ := ⟨c • μ.coeff,
    fun k t ↦ by
      change (c : ℂ) * μ.coeff (-k) t = conj ((c : ℂ) * μ.coeff k t)
      rw [μ.conj_coeff k t, map_mul, conj_ofReal],
    by
      rcases μ.bdd_coeff with ⟨C, hC⟩; refine ⟨|c| * C, ?_⟩; rintro _ ⟨k, rfl⟩
      change ‖spaceTimePMWeight α k * (c • μ.coeff k)‖ ≤ |c| * C
      rw [mul_smul_comm, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC ⟨k, rfl⟩) (abs_nonneg c)⟩
@[simp] theorem smul_coeff (c : ℝ) (μ : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ) :
    (c • μ).coeff k = c • μ.coeff k := by rfl
theorem coeff_smul (c : ℝ) (μ : SpaceTimePseudomeasure d T α) :
    (c • μ).coeff = c • μ.coeff := by rfl
instance instSMulNat : SMul ℕ (SpaceTimePseudomeasure d T α) where smul n μ := (n : ℝ) • μ
instance instSMulInt : SMul ℤ (SpaceTimePseudomeasure d T α) where smul n μ := (n : ℝ) • μ
instance instAddCommGroup : AddCommGroup (SpaceTimePseudomeasure d T α) :=
  coeff_injective.addCommGroup _ coeff_zero coeff_add coeff_neg coeff_sub
    (fun μ n ↦ by
      ext k t; change ((n : ℝ) : ℂ) * μ.coeff k t = n • μ.coeff k t; simp [nsmul_eq_mul])
    (fun μ n ↦ by
      ext k t; change ((n : ℝ) : ℂ) * μ.coeff k t = n • μ.coeff k t; simp [zsmul_eq_mul])
instance instModule : Module ℝ (SpaceTimePseudomeasure d T α) :=
  Function.Injective.module ℝ
    { toFun := coeff (d := d) (T := T) (α := α), map_zero' := coeff_zero, map_add' := coeff_add }
    coeff_injective coeff_smul

/-- The space-time pseudomeasure norm
$\|\mu\|_{\mathcal{PM}^\alpha} = \sup_{k \in \mathbb{Z}^d} \|\mu.\mathrm{weightedCoeff}\,k\|$. -/
instance instNorm : Norm (SpaceTimePseudomeasure d T α) where
  norm μ := ⨆ k : Fin d → ℤ, ‖μ.weightedCoeff k‖

theorem norm_def (μ : SpaceTimePseudomeasure d T α) :
    ‖μ‖ = ⨆ k : Fin d → ℤ, ‖μ.weightedCoeff k‖ := by rfl
theorem norm_weightedCoeff_le_norm (μ : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ) :
    ‖μ.weightedCoeff k‖ ≤ ‖μ‖ := le_ciSup μ.bdd_weightedCoeff k
theorem exp_mul_norm_coeff_le_norm (μ : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ)
    (t : Set.Icc (0 : ℝ) T) :
    Real.exp (α * (t : ℝ) * freqNorm k) * ‖μ.coeff k t‖ ≤ ‖μ‖ := by
  rw [← norm_weightedCoeff_apply]
  exact ((μ.weightedCoeff k).norm_coe_le_norm t).trans (norm_weightedCoeff_le_norm μ k)
theorem norm_le_iff {μ : SpaceTimePseudomeasure d T α} {C : ℝ} (hC : 0 ≤ C) :
    ‖μ‖ ≤ C ↔ ∀ (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T),
      Real.exp (α * (t : ℝ) * freqNorm k) * ‖μ.coeff k t‖ ≤ C := by
  rw [norm_def, ciSup_le_iff μ.bdd_weightedCoeff]; refine forall_congr' fun k ↦ ?_
  rw [ContinuousMap.norm_le _ hC]; exact forall_congr' fun t ↦ by rw [norm_weightedCoeff_apply]
theorem norm_coeff_le_norm (hα : 0 ≤ α) (μ : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ)
    (t : Set.Icc (0 : ℝ) T) : ‖μ.coeff k t‖ ≤ ‖μ‖ := by
  have hexp := Real.one_le_exp (mul_nonneg (mul_nonneg hα t.2.1) (freqNorm_nonneg k))
  have h1 : ‖μ.coeff k t‖ ≤ Real.exp (α * (t : ℝ) * freqNorm k) * ‖μ.coeff k t‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (norm_nonneg (μ.coeff k t))
  exact h1.trans (exp_mul_norm_coeff_le_norm μ k t)

theorem normedSpaceCore : NormedSpace.Core ℝ (SpaceTimePseudomeasure d T α) where
  norm_nonneg μ := (norm_nonneg (μ.weightedCoeff 0)).trans (norm_weightedCoeff_le_norm μ 0)
  norm_smul c μ := by
    rw [norm_def, norm_def, Real.norm_eq_abs, Real.mul_iSup_of_nonneg (abs_nonneg c)]
    congr 1 with k
    change ‖spaceTimePMWeight α k * (c • μ.coeff k)‖ = |c| * ‖μ.weightedCoeff k‖
    rw [mul_smul_comm, norm_smul, Real.norm_eq_abs]; rfl
  norm_triangle μ₁ μ₂ := by
    have h0 : 0 ≤ ‖μ₁‖ + ‖μ₂‖ := add_nonneg
      ((norm_nonneg (μ₁.weightedCoeff 0)).trans (norm_weightedCoeff_le_norm μ₁ 0))
      ((norm_nonneg (μ₂.weightedCoeff 0)).trans (norm_weightedCoeff_le_norm μ₂ 0))
    rw [norm_le_iff h0]; intro k t; rw [add_coeff, ContinuousMap.add_apply]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)).trans
      ((mul_add _ _ _).le.trans
        (add_le_add (exp_mul_norm_coeff_le_norm μ₁ k t) (exp_mul_norm_coeff_le_norm μ₂ k t)))
  norm_eq_zero_iff μ := by
    refine ⟨fun h0 ↦ ext fun k ↦ ?_, fun hμ ↦ ?_⟩
    · ext t; have hle := exp_mul_norm_coeff_le_norm μ k t; rw [h0] at hle
      have heq := le_antisymm hle (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      exact norm_eq_zero.1 ((mul_eq_zero.1 heq).resolve_left (Real.exp_ne_zero _))
    · subst hμ
      exact le_antisymm ((norm_le_iff le_rfl).2 fun k t ↦ by simp)
        ((norm_nonneg ((0 : SpaceTimePseudomeasure d T α).weightedCoeff 0)).trans
          (norm_weightedCoeff_le_norm (0 : SpaceTimePseudomeasure d T α) 0))

instance instNormedAddCommGroup : NormedAddCommGroup (SpaceTimePseudomeasure d T α) :=
  .ofCore normedSpaceCore
instance instNormedSpace : NormedSpace ℝ (SpaceTimePseudomeasure d T α) := .ofCore normedSpaceCore

private lemma weight_mul_neg_weight (α : ℝ) (k : Fin d → ℤ) (φ : ModeC T) :
    spaceTimePMWeight α k * (spaceTimePMWeight (-α) k * φ) = φ := by
  ext t
  simp only [ContinuousMap.mul_apply, spaceTimePMWeight_apply, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add]
  have : α * (t : ℝ) * freqNorm k + -α * (t : ℝ) * freqNorm k = 0 := by ring
  rw [this, Real.exp_zero, Complex.ofReal_one, one_mul]

private def toWeightedLInftyEquiv (d : ℕ) (T α : ℝ) :
    SpaceTimePseudomeasure d T α ≃ₗᵢ[ℝ] hermitianSpaceTimeLpSubspace d T ∞ where
  toFun μ :=
    ⟨⟨fun k ↦ μ.weightedCoeff k, by
        change Memℓp (fun k ↦ μ.weightedCoeff k) ∞; rw [memℓp_infty_iff]; exact μ.bdd_coeff⟩,
      fun k t ↦ by
        change (Real.exp (α * (t : ℝ) * freqNorm (-k)) : ℂ) * μ.coeff (-k) t =
          conj ((Real.exp (α * (t : ℝ) * freqNorm k) : ℂ) * μ.coeff k t)
        rw [freqNorm_neg, μ.conj_coeff k t, map_mul, conj_ofReal]⟩
  invFun c :=
    ⟨fun k ↦ spaceTimePMWeight (-α) k * c.1 k,
      fun k t ↦ by
        simp only [ContinuousMap.mul_apply, spaceTimePMWeight_apply, freqNorm_neg, c.2 k t,
          map_mul, conj_ofReal],
      by
        rcases (lp.memℓp c.1).bddAbove with ⟨C, hC⟩; refine ⟨C, ?_⟩; rintro _ ⟨k, rfl⟩
        dsimp only; rw [weight_mul_neg_weight]; exact hC ⟨k, rfl⟩⟩
  map_add' μ₁ μ₂ := by
    ext k t; change (μ₁ + μ₂).weightedCoeff k t = μ₁.weightedCoeff k t + μ₂.weightedCoeff k t
    simp [mul_add]
  map_smul' r μ := by
    ext k t
    change (Real.exp (α * (t : ℝ) * freqNorm k) : ℂ) * ((r : ℂ) * μ.coeff k t) =
      (r : ℂ) * ((Real.exp (α * (t : ℝ) * freqNorm k) : ℂ) * μ.coeff k t); ring
  left_inv μ := by
    ext k t; dsimp only [weightedCoeff]
    have h := weight_mul_neg_weight (-α) k (μ.coeff k); rw [neg_neg] at h
    exact DFunLike.congr_fun h t
  right_inv c := by
    ext k t; dsimp only [weightedCoeff]
    exact DFunLike.congr_fun (weight_mul_neg_weight α k (c.1 k)) t
  norm_map' μ := by
    change ‖(⟨fun k ↦ μ.weightedCoeff k, _⟩ : lp (fun _ : Fin d → ℤ ↦ ModeC T) ∞)‖ = ‖μ‖
    rw [lp.norm_eq_ciSup, norm_def]

instance instCompleteSpace (d : ℕ) (T α : ℝ) : CompleteSpace (SpaceTimePseudomeasure d T α) := by
  have : CompleteSpace (hermitianSpaceTimeLpSubspace d T ∞) :=
    (isClosed_hermitianSpaceTimeLpSubspace d T ∞).completeSpace_coe
  exact ((toWeightedLInftyEquiv d T α).isometry.isUniformInducing.completeSpace_congr
    (toWeightedLInftyEquiv d T α).surjective).2 inferInstance

/-- Spatial pseudomeasure slice $\mu(\cdot, t) \in PM^{\alpha t}(\mathbb{T}^d)$. -/
def slice (μ : SpaceTimePseudomeasure d T α) (t : Set.Icc (0 : ℝ) T) :
    PseudomeasureSpace d (α * (t : ℝ)) where
  coeff k := μ.coeff k t
  conj_coeff k := μ.conj_coeff k t
  bdd_coeff := ⟨‖μ‖, by rintro _ ⟨k, rfl⟩; exact μ.exp_mul_norm_coeff_le_norm k t⟩

@[simp] theorem slice_coeff (μ : SpaceTimePseudomeasure d T α) (t : Set.Icc (0 : ℝ) T)
    (k : Fin d → ℤ) : (μ.slice t).coeff k = μ.coeff k t := by rfl
theorem norm_slice_le (μ : SpaceTimePseudomeasure d T α) (t : Set.Icc (0 : ℝ) T) :
    ‖μ.slice t‖ ≤ ‖μ‖ :=
  PseudomeasureSpace.norm_le_iff.2 fun k ↦ μ.exp_mul_norm_coeff_le_norm k t
@[simp] theorem slice_zero (t : Set.Icc (0 : ℝ) T) :
    (0 : SpaceTimePseudomeasure d T α).slice t = 0 := by ext k; rfl
@[simp] theorem slice_add (μ₁ μ₂ : SpaceTimePseudomeasure d T α) (t : Set.Icc (0 : ℝ) T) :
    (μ₁ + μ₂).slice t = μ₁.slice t + μ₂.slice t := by ext k; rfl
@[simp] theorem slice_sub (μ₁ μ₂ : SpaceTimePseudomeasure d T α) (t : Set.Icc (0 : ℝ) T) :
    (μ₁ - μ₂).slice t = μ₁.slice t - μ₂.slice t := by ext k; rfl

/-- Initial time slice $\mu(\cdot, 0) \in PM^0(\mathbb{T}^d)$ for $0 \le T$. -/
def sliceZero (hT : 0 ≤ T) (μ : SpaceTimePseudomeasure d T α) : PseudomeasureSpace d 0 :=
  PseudomeasureSpace.castLE (by simp : (0 : ℝ) ≤ α * (0 : ℝ)) (μ.slice ⟨0, Set.left_mem_Icc.2 hT⟩)
@[simp] theorem sliceZero_coeff (hT : 0 ≤ T) (μ : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ) :
    (μ.sliceZero hT).coeff k = μ.coeff k ⟨0, Set.left_mem_Icc.2 hT⟩ := by simp [sliceZero]
theorem norm_sliceZero_le (hT : 0 ≤ T) (μ : SpaceTimePseudomeasure d T α) :
    ‖μ.sliceZero hT‖ ≤ ‖μ‖ :=
  (PseudomeasureSpace.norm_castLE_le _ _).trans (μ.norm_slice_le ⟨0, Set.left_mem_Icc.2 hT⟩)
@[simp] theorem sliceZero_zero (hT : 0 ≤ T) :
    (0 : SpaceTimePseudomeasure d T α).sliceZero hT = 0 := by ext k; simp [sliceZero]
@[simp] theorem sliceZero_add (hT : 0 ≤ T) (μ₁ μ₂ : SpaceTimePseudomeasure d T α) :
    (μ₁ + μ₂).sliceZero hT = μ₁.sliceZero hT + μ₂.sliceZero hT := by ext k; simp [sliceZero]
@[simp] theorem sliceZero_sub (hT : 0 ≤ T) (μ₁ μ₂ : SpaceTimePseudomeasure d T α) :
    (μ₁ - μ₂).sliceZero hT = μ₁.sliceZero hT - μ₂.sliceZero hT := by ext k; simp [sliceZero]

/-- Terminal time slice $\mu(\cdot, T) \in PM^{\alpha T}(\mathbb{T}^d)$ for $0 \le T$. -/
def sliceTerminal (hT : 0 ≤ T) (μ : SpaceTimePseudomeasure d T α) :
    PseudomeasureSpace d (α * T) := μ.slice ⟨T, Set.right_mem_Icc.2 hT⟩
@[simp] theorem sliceTerminal_coeff (hT : 0 ≤ T) (μ : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) : (μ.sliceTerminal hT).coeff k = μ.coeff k ⟨T, Set.right_mem_Icc.2 hT⟩ := by
  rfl
theorem norm_sliceTerminal_le (hT : 0 ≤ T) (μ : SpaceTimePseudomeasure d T α) :
    ‖μ.sliceTerminal hT‖ ≤ ‖μ‖ := μ.norm_slice_le ⟨T, Set.right_mem_Icc.2 hT⟩
@[simp] theorem sliceTerminal_zero (hT : 0 ≤ T) :
    (0 : SpaceTimePseudomeasure d T α).sliceTerminal hT = 0 := by ext k; rfl
@[simp] theorem sliceTerminal_add (hT : 0 ≤ T) (μ₁ μ₂ : SpaceTimePseudomeasure d T α) :
    (μ₁ + μ₂).sliceTerminal hT = μ₁.sliceTerminal hT + μ₂.sliceTerminal hT := by ext k; rfl
@[simp] theorem sliceTerminal_sub (hT : 0 ≤ T) (μ₁ μ₂ : SpaceTimePseudomeasure d T α) :
    (μ₁ - μ₂).sliceTerminal hT = μ₁.sliceTerminal hT - μ₂.sliceTerminal hT := by ext k; rfl

private def castLERaw {α α' : ℝ} (_hT : 0 ≤ T) (h : α ≤ α') (μ : SpaceTimePseudomeasure d T α') :
    SpaceTimePseudomeasure d T α :=
  ofPointwiseBound μ.coeff μ.conj_coeff (norm_nonneg μ) fun k t ↦
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h t.2.1) (freqNorm_nonneg k)))
      (norm_nonneg _)).trans (μ.exp_mul_norm_coeff_le_norm k t)
private lemma norm_castLERaw_le {α α' : ℝ} (hT : 0 ≤ T) (h : α ≤ α')
    (μ : SpaceTimePseudomeasure d T α') : ‖castLERaw hT h μ‖ ≤ ‖μ‖ :=
  (norm_le_iff (norm_nonneg μ)).2 fun k t ↦
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h t.2.1) (freqNorm_nonneg k)))
      (norm_nonneg _)).trans (μ.exp_mul_norm_coeff_le_norm k t)

/-- Contractive continuous linear inclusion
$\mathcal{PM}^{\alpha'} \toL[\mathbb{R}] \mathcal{PM}^\alpha$ for $\alpha \le \alpha'$. -/
def castLE {α α' : ℝ} (hT : 0 ≤ T) (h : α ≤ α') :
    SpaceTimePseudomeasure d T α' →L[ℝ] SpaceTimePseudomeasure d T α :=
  LinearMap.mkContinuous
    { toFun := castLERaw hT h, map_add' := fun _ _ ↦ by ext k; rfl,
      map_smul' := fun _ _ ↦ by ext k; rfl }
    1 fun μ ↦ by simpa using norm_castLERaw_le hT h μ
@[simp] theorem castLE_coeff {α α' : ℝ} (hT : 0 ≤ T) (h : α ≤ α')
    (μ : SpaceTimePseudomeasure d T α') (k : Fin d → ℤ) :
    (castLE hT h μ).coeff k = μ.coeff k := by rfl
theorem norm_castLE_le {α α' : ℝ} (hT : 0 ≤ T) (h : α ≤ α')
    (μ : SpaceTimePseudomeasure d T α') : ‖castLE hT h μ‖ ≤ ‖μ‖ := norm_castLERaw_le hT h μ
end SpaceTimePseudomeasure

private lemma summable_norm_wiener_pm_conv {d : ℕ} {T α β : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (hβ : α * T ≤ β) (f : SpaceTimeWiener d T β) (g : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) :
    Summable fun j : Fin d → ℤ ↦ ‖spaceTimeFourierCoeff f.toContinuousMap (k - j)‖ * ‖g‖ :=
  ((Equiv.subLeft k).summable_iff.2
    (f.summable_norm_fourierCoeff ((mul_nonneg hα hT).trans hβ))).mul_right ‖g‖

private lemma summable_wiener_pm_conv_at {d : ℕ} {T α β : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (hβ : α * T ≤ β) (f : SpaceTimeWiener d T β) (g : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
    Summable fun j : Fin d → ℤ ↦
      ‖spaceTimeFourierCoeff f.toContinuousMap (k - j) t * g.coeff j t‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun j ↦ by
      rw [norm_mul]
      exact mul_le_mul ((spaceTimeFourierCoeff f.toContinuousMap (k - j)).norm_coe_le_norm t)
        (g.norm_coeff_le_norm hα j t) (norm_nonneg _) (norm_nonneg _))
    (summable_norm_wiener_pm_conv hT hα hβ f g k)

private def mulWienerPMCoeff {d : ℕ} {T α β : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α) (hβ : α * T ≤ β)
    (f : SpaceTimeWiener d T β) (g : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ) :
    C(Set.Icc (0 : ℝ) T, ℂ) where
  toFun t := ∑' j : Fin d → ℤ, spaceTimeFourierCoeff f.toContinuousMap (k - j) t * g.coeff j t
  continuous_toFun := continuous_tsum
    (fun j ↦ (spaceTimeFourierCoeff f.toContinuousMap (k - j)).continuous.mul
      (g.coeff j).continuous)
    (summable_norm_wiener_pm_conv hT hα hβ f g k) fun j t ↦ by
      rw [norm_mul]
      exact mul_le_mul ((spaceTimeFourierCoeff f.toContinuousMap (k - j)).norm_coe_le_norm t)
        (g.norm_coeff_le_norm hα j t) (norm_nonneg _) (norm_nonneg _)

private lemma exp_mul_norm_mulWienerPMCoeff_le {d : ℕ} {T α β : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (hβ : α * T ≤ β) (f : SpaceTimeWiener d T β) (g : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
    Real.exp (α * (t : ℝ) * freqNorm k) * ‖mulWienerPMCoeff hT hα hβ f g k t‖ ≤ ‖f‖ * ‖g‖ := by
  have hsum_t := summable_wiener_pm_conv_at hT hα hβ f g k t
  have hsum_shift : Summable fun j : Fin d → ℤ ↦
      Real.exp (β * freqNorm (k - j)) * ‖spaceTimeFourierCoeff f.toContinuousMap (k - j)‖ :=
    (Equiv.subLeft k).summable_iff.2 f.summable_fourierCoeff
  have hterm (j : Fin d → ℤ) :
      Real.exp (α * (t : ℝ) * freqNorm k) *
          ‖spaceTimeFourierCoeff f.toContinuousMap (k - j) t * g.coeff j t‖ ≤
        (Real.exp (β * freqNorm (k - j)) *
          ‖spaceTimeFourierCoeff f.toContinuousMap (k - j)‖) * ‖g‖ := by
    have hαt : α * (t : ℝ) ≤ β := (mul_le_mul_of_nonneg_left t.2.2 hα).trans hβ
    have hexp : Real.exp (α * (t : ℝ) * freqNorm k) ≤
        Real.exp (β * freqNorm (k - j)) * Real.exp (α * (t : ℝ) * freqNorm j) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      linarith [mul_le_mul_of_nonneg_left (freqNorm_le_sub_add k j) (mul_nonneg hα t.2.1),
        mul_le_mul_of_nonneg_right hαt (freqNorm_nonneg (k - j))]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hexp (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans <|
      (by ring : _ = (Real.exp (β * freqNorm (k - j)) *
          ‖spaceTimeFourierCoeff f.toContinuousMap (k - j) t‖) *
        (Real.exp (α * (t : ℝ) * freqNorm j) * ‖g.coeff j t‖)).le.trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left
        ((spaceTimeFourierCoeff f.toContinuousMap (k - j)).norm_coe_le_norm t) (Real.exp_nonneg _))
        (g.exp_mul_norm_coeff_le_norm j t) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
        (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  have hshift : (∑' j : Fin d → ℤ, Real.exp (β * freqNorm (k - j)) *
      ‖spaceTimeFourierCoeff f.toContinuousMap (k - j)‖) = ‖f‖ :=
    (Equiv.subLeft k).tsum_eq
      (fun n ↦ Real.exp (β * freqNorm n) * ‖spaceTimeFourierCoeff f.toContinuousMap n‖)
  calc Real.exp (α * (t : ℝ) * freqNorm k) * ‖mulWienerPMCoeff hT hα hβ f g k t‖
      ≤ ∑' j : Fin d → ℤ, Real.exp (α * (t : ℝ) * freqNorm k) *
          ‖spaceTimeFourierCoeff f.toContinuousMap (k - j) t * g.coeff j t‖ :=
        (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_t) (Real.exp_nonneg _)).trans_eq
          (hsum_t.tsum_mul_left _).symm
    _ ≤ ∑' j : Fin d → ℤ, (Real.exp (β * freqNorm (k - j)) *
          ‖spaceTimeFourierCoeff f.toContinuousMap (k - j)‖) * ‖g‖ :=
        (hsum_t.mul_left _).tsum_le_tsum hterm (hsum_shift.mul_right ‖g‖)
    _ = ‖f‖ * ‖g‖ := by rw [hsum_shift.tsum_mul_right ‖g‖, hshift]

private def mulWienerPMRaw {d : ℕ} {T α β : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α) (hβ : α * T ≤ β)
    (f : SpaceTimeWiener d T β) (g : SpaceTimePseudomeasure d T α) :
    SpaceTimePseudomeasure d T α :=
  SpaceTimePseudomeasure.ofPointwiseBound (mulWienerPMCoeff hT hα hβ f g)
    (fun k t ↦ by
      change (∑' j : Fin d → ℤ,
          spaceTimeFourierCoeff f.toContinuousMap (-k - j) t * g.coeff j t) =
        conj (∑' j : Fin d → ℤ, spaceTimeFourierCoeff f.toContinuousMap (k - j) t * g.coeff j t)
      rw [conj_tsum, ← (Equiv.neg (Fin d → ℤ)).tsum_eq
        (fun j ↦ spaceTimeFourierCoeff f.toContinuousMap (-k - j) t * g.coeff j t)]
      congr 1 with j; have hneg : -k - -j = -(k - j) := by abel
      rw [Equiv.neg_apply, hneg, spaceTimeFourierCoeff_neg_freq, g.conj_coeff j t, map_mul])
    (mul_nonneg (norm_nonneg f) (norm_nonneg g)) (exp_mul_norm_mulWienerPMCoeff_le hT hα hβ f g)

/-- Continuous bilinear product $\mathcal{B}_\beta \times \mathcal{PM}^\alpha \to
\mathcal{PM}^\alpha$ via spatial mode convolution for $0 \le T$, $0 \le \alpha$, and
$\alpha T \le \beta$. -/
def mulWienerPseudomeasure {d : ℕ} {T α β : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α) (hβ : α * T ≤ β) :
    SpaceTimeWiener d T β →L[ℝ] SpaceTimePseudomeasure d T α →L[ℝ]
      SpaceTimePseudomeasure d T α :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (mulWienerPMRaw hT hα hβ)
      (fun f₁ f₂ g ↦ by
        ext k t; simp only [mulWienerPMRaw, SpaceTimePseudomeasure.add_coeff,
          SpaceTimePseudomeasure.ofPointwiseBound_coeff, ContinuousMap.add_apply, mulWienerPMCoeff,
          ContinuousMap.coe_mk]
        rw [← (summable_wiener_pm_conv_at hT hα hβ f₁ g k t).of_norm.tsum_add
          (summable_wiener_pm_conv_at hT hα hβ f₂ g k t).of_norm]
        congr 1 with j; rw [SpaceTimeWiener.toContinuousMap_add, spaceTimeFourierCoeff_add,
          ContinuousMap.add_apply, add_mul])
      (fun r f g ↦ by
        ext k t; simp only [mulWienerPMRaw, SpaceTimePseudomeasure.smul_coeff,
          SpaceTimePseudomeasure.ofPointwiseBound_coeff, ContinuousMap.smul_apply,
          Complex.real_smul, mulWienerPMCoeff, ContinuousMap.coe_mk]
        rw [← (summable_wiener_pm_conv_at hT hα hβ f g k t).of_norm.tsum_mul_left (r : ℂ)]
        congr 1 with j; rw [SpaceTimeWiener.toContinuousMap_smul, spaceTimeFourierCoeff_smul,
          ContinuousMap.smul_apply, Complex.real_smul, mul_assoc])
      (fun f g₁ g₂ ↦ by
        ext k t; simp only [mulWienerPMRaw, SpaceTimePseudomeasure.add_coeff,
          SpaceTimePseudomeasure.ofPointwiseBound_coeff, ContinuousMap.add_apply, mulWienerPMCoeff,
          ContinuousMap.coe_mk]
        rw [← (summable_wiener_pm_conv_at hT hα hβ f g₁ k t).of_norm.tsum_add
          (summable_wiener_pm_conv_at hT hα hβ f g₂ k t).of_norm]
        congr 1 with j; exact mul_add _ _ _)
      (fun r f g ↦ by
        ext k t; simp only [mulWienerPMRaw, SpaceTimePseudomeasure.smul_coeff,
          SpaceTimePseudomeasure.ofPointwiseBound_coeff, ContinuousMap.smul_apply,
          Complex.real_smul, mulWienerPMCoeff, ContinuousMap.coe_mk]
        rw [← (summable_wiener_pm_conv_at hT hα hβ f g k t).of_norm.tsum_mul_left (r : ℂ)]
        congr 1 with j; ring))
    1 fun f g ↦ by
      rw [one_mul, LinearMap.mk₂_apply]
      exact (SpaceTimePseudomeasure.norm_le_iff (mul_nonneg (norm_nonneg f) (norm_nonneg g))).2
        (exp_mul_norm_mulWienerPMCoeff_le hT hα hβ f g)

@[simp] theorem mulWienerPseudomeasure_coeff {d : ℕ} {T α β : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (hβ : α * T ≤ β) (f : SpaceTimeWiener d T β) (g : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
    (mulWienerPseudomeasure hT hα hβ f g).coeff k t =
      ∑' j : Fin d → ℤ, spaceTimeFourierCoeff f.toContinuousMap (k - j) t * g.coeff j t := by rfl
theorem norm_mulWienerPseudomeasure_le {d : ℕ} {T α β : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (hβ : α * T ≤ β) (f : SpaceTimeWiener d T β) (g : SpaceTimePseudomeasure d T α) :
    ‖mulWienerPseudomeasure hT hα hβ f g‖ ≤ ‖f‖ * ‖g‖ :=
  (SpaceTimePseudomeasure.norm_le_iff (mul_nonneg (norm_nonneg f) (norm_nonneg g))).2
    (exp_mul_norm_mulWienerPMCoeff_le hT hα hβ f g)

private lemma dualPairing_slice_eq_tsum_re {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f : SpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α)
    (t : Set.Icc (0 : ℝ) T) :
    dualPairing (WienerSpace.castLE (mul_nonneg hα hT) (f.slice t))
        (PseudomeasureSpace.castLE (mul_nonneg hα t.2.1) (m.slice t)) =
      (∑' k : Fin d → ℤ, spaceTimeFourierCoeff f.toContinuousMap k t * m.coeff (-k) t).re := by
  rw [dualPairing_def]; congr 1; congr 1 with k
  have hf : (WienerSpace.castLE (mul_nonneg hα hT) (f.slice t) : Torus d → ℝ) = f.slice t :=
    funext (WienerSpace.castLE_apply _ (f.slice t))
  rw [hf, SpaceTimeWiener.torusFourierCoeff_slice, PseudomeasureSpace.castLE_coeff,
    SpaceTimePseudomeasure.slice_coeff]

private def spaceTimePairingRaw {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f : SpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
    C(Set.Icc (0 : ℝ) T, ℝ) where
  toFun t := dualPairing (WienerSpace.castLE (mul_nonneg hα hT) (f.slice t))
    (PseudomeasureSpace.castLE (mul_nonneg hα t.2.1) (m.slice t))
  continuous_toFun := (Complex.continuous_re.comp <| continuous_tsum
    (f := fun k t ↦ spaceTimeFourierCoeff f.toContinuousMap k t * m.coeff (-k) t)
    (fun k ↦ (spaceTimeFourierCoeff f.toContinuousMap k).continuous.mul (m.coeff (-k)).continuous)
    ((f.summable_norm_fourierCoeff (mul_nonneg hα hT)).mul_right ‖m‖) fun k t ↦ by
      rw [norm_mul]
      exact mul_le_mul ((spaceTimeFourierCoeff f.toContinuousMap k).norm_coe_le_norm t)
        (m.norm_coeff_le_norm hα (-k) t) (norm_nonneg _) (norm_nonneg _)).congr
    fun t ↦ (dualPairing_slice_eq_tsum_re hT hα f m t).symm

/-- Continuous bilinear spatial pairing
$(f, m) \mapsto \left(t \mapsto \int_{\mathbb{T}^d} f(x, t)\,m(x, t)\,dx\right)$ from
$\mathcal{B}_{\alpha T} \times \mathcal{PM}^\alpha$ to $C([0, T], \mathbb{R})$. -/
def spaceTimePairing {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α) :
    SpaceTimeWiener d T (α * T) →L[ℝ] SpaceTimePseudomeasure d T α →L[ℝ]
      C(Set.Icc (0 : ℝ) T, ℝ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (spaceTimePairingRaw hT hα)
      (fun f₁ f₂ m ↦ by
        ext t; simp only [spaceTimePairingRaw, ContinuousMap.add_apply, ContinuousMap.coe_mk]
        have hs : WienerSpace.castLE (mul_nonneg hα hT) ((f₁ + f₂).slice t) =
            WienerSpace.castLE (mul_nonneg hα hT) (f₁.slice t) +
              WienerSpace.castLE (mul_nonneg hα hT) (f₂.slice t) := by ext x; simp
        simp_rw [← PseudomeasureSpace.toWienerDualEquiv_apply]; rw [hs, map_add])
      (fun r f m ↦ by
        ext t; simp only [spaceTimePairingRaw, ContinuousMap.smul_apply, ContinuousMap.coe_mk]
        have hs : WienerSpace.castLE (mul_nonneg hα hT) ((r • f).slice t) =
            r • WienerSpace.castLE (mul_nonneg hα hT) (f.slice t) := by ext x; simp
        simp_rw [← PseudomeasureSpace.toWienerDualEquiv_apply]; rw [hs, map_smul])
      (fun f m₁ m₂ ↦ by
        ext t; simp only [spaceTimePairingRaw, ContinuousMap.add_apply, ContinuousMap.coe_mk]
        have hs : PseudomeasureSpace.castLE (mul_nonneg hα t.2.1) ((m₁ + m₂).slice t) =
            PseudomeasureSpace.castLE (mul_nonneg hα t.2.1) (m₁.slice t) +
              PseudomeasureSpace.castLE (mul_nonneg hα t.2.1) (m₂.slice t) := by ext k; simp
        simp_rw [← PseudomeasureSpace.toWienerDualEquiv_apply]; rw [hs, map_add]; rfl)
      (fun r f m ↦ by
        ext t; simp only [spaceTimePairingRaw, ContinuousMap.smul_apply, ContinuousMap.coe_mk]
        have hs : PseudomeasureSpace.castLE (mul_nonneg hα t.2.1) ((r • m).slice t) =
            r • PseudomeasureSpace.castLE (mul_nonneg hα t.2.1) (m.slice t) := by ext k; simp
        simp_rw [← PseudomeasureSpace.toWienerDualEquiv_apply]; rw [hs, map_smul]; rfl))
    1 fun f m ↦ by
      rw [one_mul, LinearMap.mk₂_apply]
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg f) (norm_nonneg m))).2 fun t ↦ ?_
      change |dualPairing _ _| ≤ ‖f‖ * ‖m‖
      exact (abs_dualPairing_le _ _).trans <| mul_le_mul
        ((WienerSpace.norm_castLE_le _ _).trans (f.norm_slice_le t))
        ((PseudomeasureSpace.norm_castLE_le _ _).trans (m.norm_slice_le t))
        (norm_nonneg _) (norm_nonneg f)

@[simp] theorem spaceTimePairing_apply {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f : SpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α)
    (t : Set.Icc (0 : ℝ) T) :
    spaceTimePairing hT hα f m t =
      dualPairing (WienerSpace.castLE (mul_nonneg hα hT) (f.slice t))
        (PseudomeasureSpace.castLE (mul_nonneg hα t.2.1) (m.slice t)) := by rfl

theorem coe_spaceTimePairing_apply {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f : SpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α)
    (t : Set.Icc (0 : ℝ) T) :
    (spaceTimePairing hT hα f m t : ℂ) =
      ∑' k : Fin d → ℤ, spaceTimeFourierCoeff f.toContinuousMap k t * m.coeff (-k) t := by
  rw [spaceTimePairing_apply, coe_dualPairing]; congr 1 with k
  have hf : (WienerSpace.castLE (mul_nonneg hα hT) (f.slice t) : Torus d → ℝ) = f.slice t :=
    funext (WienerSpace.castLE_apply _ (f.slice t))
  rw [hf, SpaceTimeWiener.torusFourierCoeff_slice, PseudomeasureSpace.castLE_coeff,
    SpaceTimePseudomeasure.slice_coeff]

/-- Unweighted spatial pairing on $\mathcal{B}_0 \times \mathcal{PM}^0$. -/
def spaceTimePairingZero {d : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    SpaceTimeWiener d T 0 →L[ℝ] SpaceTimePseudomeasure d T 0 →L[ℝ] C(Set.Icc (0 : ℝ) T, ℝ) :=
  (spaceTimePairing (d := d) hT (le_rfl : (0 : ℝ) ≤ 0)).comp
    (SpaceTimeWiener.castLE (by simp : 0 * T ≤ 0))
@[simp] theorem spaceTimePairingZero_apply {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (f : SpaceTimeWiener d T 0) (m : SpaceTimePseudomeasure d T 0) (t : Set.Icc (0 : ℝ) T) :
    spaceTimePairingZero hT f m t =
      dualPairing (f.slice t)
        (PseudomeasureSpace.castLE (mul_nonneg le_rfl t.2.1) (m.slice t)) := by
  change spaceTimePairing hT (le_rfl : (0 : ℝ) ≤ 0) (SpaceTimeWiener.castLE _ f) m t = _
  rw [spaceTimePairing_apply]
  have h1 : WienerSpace.castLE (mul_nonneg le_rfl hT)
      ((SpaceTimeWiener.castLE (by simp : 0 * T ≤ 0) f).slice t) = f.slice t := by ext x; simp
  rw [h1]
theorem spaceTimePairing_eq_zero_castLE {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f : SpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
    spaceTimePairing hT hα f m = spaceTimePairingZero hT
      (SpaceTimeWiener.castLE (mul_nonneg hα hT) f) (SpaceTimePseudomeasure.castLE hT hα m) := by
  ext t; rw [spaceTimePairing_apply, spaceTimePairingZero_apply]
  have h1 : WienerSpace.castLE (mul_nonneg hα hT) (f.slice t) =
      (SpaceTimeWiener.castLE (mul_nonneg hα hT) f).slice t := by ext x; simp
  have h2 : PseudomeasureSpace.castLE (mul_nonneg hα t.2.1) (m.slice t) =
      PseudomeasureSpace.castLE (mul_nonneg le_rfl t.2.1)
        ((SpaceTimePseudomeasure.castLE hT hα m).slice t) := by ext k; simp
  rw [h1, h2]
theorem norm_spaceTimePairingZero_le {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (f : SpaceTimeWiener d T 0) (m : SpaceTimePseudomeasure d T 0) :
    ‖spaceTimePairingZero hT f m‖ ≤ ‖f‖ * ‖m‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg f) (norm_nonneg m))).2 fun t ↦ by
    rw [spaceTimePairingZero_apply, Real.norm_eq_abs]
    exact (abs_dualPairing_le _ _).trans <| mul_le_mul (f.norm_slice_le t)
      ((PseudomeasureSpace.norm_castLE_le _ _).trans (m.norm_slice_le t))
      (norm_nonneg _) (norm_nonneg f)
theorem norm_spaceTimePairing_le_castLE {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f : SpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
    ‖spaceTimePairing hT hα f m‖ ≤
      ‖SpaceTimeWiener.castLE (mul_nonneg hα hT) f‖ * ‖SpaceTimePseudomeasure.castLE hT hα m‖ := by
  rw [spaceTimePairing_eq_zero_castLE]; exact norm_spaceTimePairingZero_le hT _ _
theorem norm_spaceTimePairing_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f : SpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
    ‖spaceTimePairing hT hα f m‖ ≤ ‖f‖ * ‖m‖ :=
  (norm_spaceTimePairing_le_castLE hT hα f m).trans <|
    mul_le_mul (SpaceTimeWiener.norm_castLE_le _ f)
      (SpaceTimePseudomeasure.norm_castLE_le hT hα m) (norm_nonneg _) (norm_nonneg f)

end Papers.arxiv_2512_11210
