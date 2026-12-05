module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Long Jin, Irene Martinez, "Monotone
   three-dimensional surface and equivalent formulations of the generalized bathtub model",
   arXiv:2505.10014 (v1), https://arxiv.org/abs/2505.10014v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Papers.arxiv_2505_10014.Defs
public import Papers.arxiv_2505_10014.NModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Inverse-Coordinate Formulations with Cumulative Order as a Coordinate

Section 3.2 and Figure 3 of `arXiv:2505.10014v1` under standard Lean axioms: local $C^1$
implicit-function existence and global slice inverses for $X(t, n)$, $T(n, x)$, and
$\tilde T(n, \theta)$; exact PDE equivalences and NFD closures for the $X$- and $T$-models;
and the remaining inverse-coordinate formulations ($Z$-, $\Theta$-, $X$-, and $T$-models across
$(n, x)$, $(z, n)$, $(t, n)$, $(x, n)$, $(n, \theta)$, and $(\theta, n)$ coordinates).

* Source: `WA20-01_v13-arxiv.tex` (`arXiv:2505.10014v1`),
  Section 3.2 (lines 355–396) and Figure 3 (`equivalent-formulations-20241019.jpg`).
* Source discrepancies: None.
-/

public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2505_10014

/-! ### 1. Local Implicit-Function Existence and Global Slice Inverses -/

private theorem exists_local_implicit_of_partialSnd {H : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {u₀ v₀ w₀ : ℝ} (hΩ : IsOpen Ω) (hH : ContDiffOn ℝ 1 (Function.uncurry H) Ω)
    (hp₀ : (u₀, v₀) ∈ Ω) (hval : H u₀ v₀ = w₀)
    (hHv : partialSnd (Function.uncurry H) (u₀, v₀) ≠ 0) :
    ∃ (U : Set (ℝ × ℝ)) (V : Set ℝ) (g : ℝ → ℝ → ℝ),
      IsOpen U ∧ IsOpen V ∧ (u₀, w₀) ∈ U ∧ v₀ ∈ V ∧ ContDiffOn ℝ 1 (Function.uncurry g) U ∧
      g u₀ w₀ = v₀ ∧ (∀ p ∈ U, (p.1, g p.1 p.2) ∈ Ω ∧ g p.1 p.2 ∈ V ∧ H p.1 (g p.1 p.2) = p.2) ∧
      (∀ u w v, (u, w) ∈ U → v ∈ V → (H u v = w ↔ g u w = v)) := by
  let G : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ Function.uncurry H (q.1.1, q.2) - q.1.2
  let Ω' : Set ((ℝ × ℝ) × ℝ) := (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2)) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hu' : ((u₀, w₀), v₀) ∈ Ω' := hp₀
  have hG_cd : ContDiffOn ℝ (1 : ℕ∞ω) G Ω' :=
    (hH.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ h ↦ h).sub
      (contDiff_snd.comp contDiff_fst).contDiffOn
  let c : ℝ := partialSnd (Function.uncurry H) (u₀, v₀)
  have hG_at : ContDiffAt ℝ 1 G ((u₀, w₀), v₀) := hG_cd.contDiffAt (hΩ'.mem_nhds hu')
  have hslice : HasDerivAt (fun v ↦ G ((u₀, w₀), v)) c v₀ := by
    simpa [G, c, partialSnd_def] using
      (hH.differentiableAt_snd hΩ le_rfl hp₀).hasDerivAt.sub_const w₀
  have h_inr : HasDerivAt (fun v : ℝ ↦ ((u₀, w₀), v)) ((0 : ℝ × ℝ), (1 : ℝ)) v₀ :=
    (hasDerivAt_const v₀ (u₀, w₀)).prodMk (hasDerivAt_id v₀)
  have hL1 : fderiv ℝ G ((u₀, w₀), v₀) ((0 : ℝ × ℝ), (1 : ℝ)) = c :=
    ((hG_at.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt v₀ h_inr).unique hslice
  let L : ℝ →L[ℝ] ℝ := fderiv ℝ G ((u₀, w₀), v₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  have hL_eq : L = c • ContinuousLinearMap.id ℝ ℝ := ContinuousLinearMap.ext fun dx ↦ by
    have h1 : L dx = dx • L 1 := by
      have hdx : dx • (1 : ℝ) = dx := by simp
      rw [← hdx, L.map_smul dx 1, hdx]
    have hL1' : L 1 = c := by simpa [L] using hL1
    simp [h1, hL1', smul_eq_mul, mul_comm]
  let Linv : ℝ →L[ℝ] ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hc : c ≠ 0 := hHv
  have hcomp1 : L.comp Linv = ContinuousLinearMap.id ℝ ℝ := ContinuousLinearMap.ext fun x ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hL_eq, Linv,
      smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hcomp2 : Linv.comp L = ContinuousLinearMap.id ℝ ℝ := ContinuousLinearMap.ext fun x ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hL_eq, Linv,
      smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hi : L.IsInvertible := ⟨ContinuousLinearEquiv.equivOfInverse' L Linv hcomp1 hcomp2,
    ContinuousLinearEquiv.toContinuousLinearMap_equivOfInverse' L Linv hcomp1 hcomp2⟩
  obtain ⟨U₁, hU₁, hu₁, hg₀⟩ :=
    hG_cd.exists_isOpen_contDiffOn_implicitFunction hΩ' hu' one_ne_zero hi
  let g₀ : ℝ × ℝ → ℝ := (hG_cd.contDiffAt (hΩ'.mem_nhds hu')).implicitFunction one_ne_zero hi
  have hg₀_self : g₀ (u₀, w₀) = v₀ := ContDiffAt.implicitFunction_apply_self _ one_ne_zero hi
  have hg₀_iff : ∀ᶠ q in 𝓝 ((u₀, w₀), v₀), G q = G ((u₀, w₀), v₀) ↔ g₀ q.1 = q.2 :=
    ContDiffAt.eventually_apply_eq_iff_implicitFunction _ one_ne_zero hi
  rw [nhds_prod_eq, Filter.eventually_iff, Filter.mem_prod_iff] at hg₀_iff
  obtain ⟨s₁, hs₁, s₂, hs₂, hs_sub⟩ := hg₀_iff
  obtain ⟨U₀, hU₀_sub, hU₀, hu₀⟩ := mem_nhds_iff.mp hs₁
  obtain ⟨V, hV_sub, hV, hv₀⟩ := mem_nhds_iff.mp hs₂
  have hcont_g₀ : ContinuousAt g₀ (u₀, w₀) := hg₀.continuousOn.continuousAt (hU₁.mem_nhds hu₁)
  have hmem_Ω : {p : ℝ × ℝ | (p.1, g₀ p) ∈ Ω} ∈ 𝓝 (u₀, w₀) :=
    (continuousAt_fst.prodMk hcont_g₀).preimage_mem_nhds
      (by simpa [hg₀_self] using hΩ.mem_nhds hp₀)
  have hmem_V : g₀ ⁻¹' V ∈ 𝓝 (u₀, w₀) :=
    hcont_g₀.preimage_mem_nhds (by simpa [hg₀_self] using hV.mem_nhds hv₀)
  obtain ⟨U, hU_sub, hU, hu_mem⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem (hU₁.mem_nhds hu₁) (hU₀.mem_nhds hu₀)) (inter_mem hmem_Ω hmem_V))
  have hG0 : G ((u₀, w₀), v₀) = 0 := by simp [G, hval]
  refine ⟨U, V, Function.curry g₀, hU, hV, hu_mem, hv₀, hg₀.mono fun p hp ↦ (hU_sub hp).1.1,
    hg₀_self, fun p hp ↦ ?_, fun u w v huw hv ↦ ?_⟩
  · have hsub := hU_sub hp
    have hprod : (p, g₀ p) ∈ s₁ ×ˢ s₂ := ⟨hU₀_sub hsub.1.2, hV_sub hsub.2.2⟩
    have hiff : G (p, g₀ p) = G ((u₀, w₀), v₀) ↔ g₀ p = g₀ p := hs_sub hprod
    exact ⟨hsub.2.1, hsub.2.2, sub_eq_zero.mp (hG0 ▸ hiff.mpr rfl)⟩
  · have hprod : ((u, w), v) ∈ s₁ ×ˢ s₂ := ⟨hU₀_sub (hU_sub huw).1.2, hV_sub hv⟩
    have hiff : G ((u, w), v) = G ((u₀, w₀), v₀) ↔ g₀ (u, w) = v := hs_sub hprod
    rw [hG0] at hiff; simpa [G, sub_eq_zero] using hiff

/-- Local IFT existence and $C^1$ regularity of $x = X(t, n)$ solving $N(t, x) = n$. -/
theorem exists_local_remDistOfOrder {N : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {t₀ x₀ n₀ : ℝ}
    (hΩ : IsOpen Ω) (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω) (hp₀ : (t₀, x₀) ∈ Ω)
    (hval : N t₀ x₀ = n₀) (hNx : partialSnd (Function.uncurry N) (t₀, x₀) ≠ 0) :
    ∃ (U : Set (ℝ × ℝ)) (V : Set ℝ) (X : ℝ → ℝ → ℝ),
      IsOpen U ∧ IsOpen V ∧ (t₀, n₀) ∈ U ∧ x₀ ∈ V ∧ ContDiffOn ℝ 1 (Function.uncurry X) U ∧
      X t₀ n₀ = x₀ ∧ (∀ p ∈ U, (p.1, X p.1 p.2) ∈ Ω ∧ X p.1 p.2 ∈ V ∧ N p.1 (X p.1 p.2) = p.2) ∧
      (∀ t n x, (t, n) ∈ U → x ∈ V → (N t x = n ↔ X t n = x)) :=
  exists_local_implicit_of_partialSnd hΩ hN hp₀ hval hNx

/-- Local IFT existence and $C^1$ regularity of $t = T(n, x)$ solving $N(t, x) = n$. -/
theorem exists_local_timeOfOrder {N : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {t₀ x₀ n₀ : ℝ}
    (hΩ : IsOpen Ω) (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω) (hp₀ : (t₀, x₀) ∈ Ω)
    (hval : N t₀ x₀ = n₀) (hNt : partialFst (Function.uncurry N) (t₀, x₀) ≠ 0) :
    ∃ (U : Set (ℝ × ℝ)) (V : Set ℝ) (T : ℝ → ℝ → ℝ),
      IsOpen U ∧ IsOpen V ∧ (n₀, x₀) ∈ U ∧ t₀ ∈ V ∧ ContDiffOn ℝ 1 (Function.uncurry T) U ∧
      T n₀ x₀ = t₀ ∧ (∀ p ∈ U, (T p.1 p.2, p.2) ∈ Ω ∧ T p.1 p.2 ∈ V ∧ N (T p.1 p.2) p.2 = p.1) ∧
      (∀ n x t, (n, x) ∈ U → t ∈ V → (N t x = n ↔ T n x = t)) := by
  let H : ℝ → ℝ → ℝ := fun x t ↦ N t x
  have hH_cd : ContDiffOn ℝ 1 (Function.uncurry H) (Prod.swap ⁻¹' Ω) :=
    hN.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ h ↦ h
  have hHv : partialSnd (Function.uncurry H) (x₀, t₀) ≠ 0 := by
    simpa [H, partialSnd_def, partialFst_def] using hNt
  obtain ⟨U₀, V, T₀, hU₀, hV, hx₀n₀, ht₀, hT₀_cd, hT₀_self, hT₀_mem, hT₀_iff⟩ :=
    exists_local_implicit_of_partialSnd (hΩ.preimage continuous_swap) hH_cd hp₀ hval hHv
  refine ⟨Prod.swap ⁻¹' U₀, V, fun n x ↦ T₀ x n, hU₀.preimage continuous_swap, hV, hx₀n₀, ht₀,
    hT₀_cd.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ h ↦ h, hT₀_self,
    fun p hp ↦ hT₀_mem (p.2, p.1) hp, fun n x t hnx ht ↦ hT₀_iff x n t hnx ht⟩

/-- Global slice-inverse remaining distance $X(t, n) = (N(t, \cdot)|_S)^{-1}(n)$. -/
def remDistOfOrder (N : ℝ → ℝ → ℝ) (S : Set ℝ) (t n : ℝ) : ℝ := Function.invFunOn (N t) S n

theorem remDistOfOrder_def (N : ℝ → ℝ → ℝ) (S : Set ℝ) :
    remDistOfOrder N S = fun t n ↦ Function.invFunOn (N t) S n := by rfl

@[simp] theorem remDistOfOrder_apply (N : ℝ → ℝ → ℝ) (S : Set ℝ) (t n : ℝ) :
    remDistOfOrder N S t n = Function.invFunOn (N t) S n := by rfl

/-- Left inverse identity $X(t, N(t, x)) = x$ for $x \in S$ under strict monotonicity. -/
theorem remDistOfOrder_apply_eq {N : ℝ → ℝ → ℝ} {S : Set ℝ} {t x : ℝ}
    (hmono : StrictMonoOn (N t) S) (hx : x ∈ S) : remDistOfOrder N S t (N t x) = x :=
  hmono.injOn.leftInvOn_invFunOn hx

/-- Right inverse identity $N(t, X(t, n)) = n$ and slice membership when $n \in N(t, S)$. -/
theorem apply_remDistOfOrder_eq {N : ℝ → ℝ → ℝ} {S : Set ℝ} {t n : ℝ} (hn : n ∈ N t '' S) :
    remDistOfOrder N S t n ∈ S ∧ N t (remDistOfOrder N S t n) = n :=
  ⟨Function.invFunOn_mem hn, Function.invFunOn_eq hn⟩

/-- Strict monotonicity of `remDistOfOrder N S t` on $N(t, S)$. -/
theorem strictMonoOn_remDistOfOrder {N : ℝ → ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (hmono : StrictMonoOn (N t) S) : StrictMonoOn (remDistOfOrder N S t) (N t '' S) := by
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hlt
  rw [remDistOfOrder_apply_eq hmono hx₁, remDistOfOrder_apply_eq hmono hx₂]
  by_contra hle; push Not at hle; exact hlt.not_ge (hmono.monotoneOn hx₂ hx₁ hle)

/-- Global spatial slice-inverse characterization for `cumulFlow`. -/
theorem cumulFlow_remDistOfOrder_eq {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T t n : ℝ}
    (ht : 0 < t) (htT : t ≤ T) (hF₀ : Monotone F₀) (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_pos : ∀ s ∈ Ioo 0 t, 0 < f s)
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφ_strict : ∀ s ∈ Ioo 0 t, StrictMono (φ s)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hn : n ∈ range (cumulFlow F₀ f φ v t)) :
    cumulFlow F₀ f φ v t (remDistOfOrder (cumulFlow F₀ f φ v) univ t n) = n ∧
      (∀ x : ℝ, remDistOfOrder (cumulFlow F₀ f φ v) univ t (cumulFlow F₀ f φ v t x) = x) := by
  have hstrict : StrictMonoOn (cumulFlow F₀ f φ v t) univ := fun x₁ _ x₂ _ hx ↦
    cumulFlow_strictMono_space ht htT hF₀ hf_cont hf_pos hφ_cont hφ_strict hv_cont hx
  have him : n ∈ cumulFlow F₀ f φ v t '' univ := by simpa using hn
  exact ⟨(apply_remDistOfOrder_eq him).2, fun x ↦ remDistOfOrder_apply_eq hstrict (mem_univ x)⟩

/-- Global slice-inverse arrival time $T(n, x) = (N(\cdot, x)|_S)^{-1}(n)$. -/
def timeOfOrder (N : ℝ → ℝ → ℝ) (S : Set ℝ) (n x : ℝ) : ℝ :=
  Function.invFunOn (fun t ↦ N t x) S n

theorem timeOfOrder_def (N : ℝ → ℝ → ℝ) (S : Set ℝ) :
    timeOfOrder N S = fun n x ↦ Function.invFunOn (fun t ↦ N t x) S n := by rfl

@[simp] theorem timeOfOrder_apply (N : ℝ → ℝ → ℝ) (S : Set ℝ) (n x : ℝ) :
    timeOfOrder N S n x = Function.invFunOn (fun t ↦ N t x) S n := by rfl

/-- Left inverse identity $T(N(t, x), x) = t$ for $t \in S$ under strict monotonicity. -/
theorem timeOfOrder_apply_eq {N : ℝ → ℝ → ℝ} {S : Set ℝ} {t x : ℝ}
    (hmono : StrictMonoOn (fun s ↦ N s x) S) (ht : t ∈ S) : timeOfOrder N S (N t x) x = t :=
  hmono.injOn.leftInvOn_invFunOn ht

/-- Right inverse identity $N(T(n, x), x) = n$ and slice membership when $n \in N(S, x)$. -/
theorem apply_timeOfOrder_eq {N : ℝ → ℝ → ℝ} {S : Set ℝ} {n x : ℝ}
    (hn : n ∈ (fun s ↦ N s x) '' S) :
    timeOfOrder N S n x ∈ S ∧ N (timeOfOrder N S n x) x = n :=
  ⟨Function.invFunOn_mem hn, Function.invFunOn_eq hn⟩

/-- Strict monotonicity of `n ↦ timeOfOrder N S n x` on $\{N(s, x) \mid s \in S\}$. -/
theorem strictMonoOn_timeOfOrder {N : ℝ → ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hmono : StrictMonoOn (fun s ↦ N s x) S) :
    StrictMonoOn (fun n ↦ timeOfOrder N S n x) ((fun s ↦ N s x) '' S) := by
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hlt; dsimp only
  rw [timeOfOrder_apply_eq hmono ht₁, timeOfOrder_apply_eq hmono ht₂]
  by_contra hle; push Not at hle; exact hlt.not_ge (hmono.monotoneOn ht₂ ht₁ hle)

/-- Global temporal slice-inverse characterization for `cumulFlow` on $[0, T]$. -/
theorem cumulFlow_timeOfOrder_eq {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T n x : ℝ}
    (hT : 0 ≤ T) (hv_cont : ContinuousOn v (Icc 0 T)) (hv_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ v s)
    (hF₀ : Monotone F₀) (hf_cont : ContinuousOn f (Icc 0 T)) (hf_pos : ∀ s ∈ Ioo 0 T, 0 < f s)
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφ_mono : ∀ s ∈ Icc 0 T, Monotone (φ s))
    (hφ_pos : ∀ t₁ t₂ : ℝ, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T → t₁ < t₂ → ∀ s ∈ Ioo t₁ t₂, 0 < φ s x)
    (hn : n ∈ (fun s ↦ cumulFlow F₀ f φ v s x) '' Icc 0 T) :
    timeOfOrder (cumulFlow F₀ f φ v) (Icc 0 T) n x ∈ Icc 0 T ∧
      cumulFlow F₀ f φ v (timeOfOrder (cumulFlow F₀ f φ v) (Icc 0 T) n x) x = n ∧
      (∀ t ∈ Icc 0 T,
        timeOfOrder (cumulFlow F₀ f φ v) (Icc 0 T) (cumulFlow F₀ f φ v t x) x = t) := by
  have hstrict : StrictMonoOn (fun s ↦ cumulFlow F₀ f φ v s x) (Icc 0 T) :=
    fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ cumulFlow_strictMono_time hT ht₁ ht₂ ht₁₂ hv_cont hv_nonneg hF₀
      hf_cont hf_pos hφ_cont hφ_mono (hφ_pos t₁ t₂ ht₁ ht₂ ht₁₂)
  obtain ⟨ht_mem, hval⟩ := apply_timeOfOrder_eq hn
  exact ⟨ht_mem, hval, fun t ht ↦ timeOfOrder_apply_eq hstrict ht⟩

/-! ### 2. Equivalent $X$-Model in $(t, n)$ Coordinates -/

/-- Implicit differentiation identities for $N(t, X(t, n)) = n$ on an open set $U$. -/
theorem partial_remDistOfOrder_eq {N X : ℝ → ℝ → ℝ} {U Ω : Set (ℝ × ℝ)} {t n : ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω)
    (hX : ContDiffOn ℝ 1 (Function.uncurry X) U) (htn : (t, n) ∈ U) (hpΩ : (t, X t n) ∈ Ω)
    (hinv : ∀ p ∈ U, N p.1 (X p.1 p.2) = p.2) :
    (partialFst (Function.uncurry N) (t, X t n) +
        partialSnd (Function.uncurry N) (t, X t n) * partialFst (Function.uncurry X) (t, n) = 0) ∧
      partialSnd (Function.uncurry N) (t, X t n) *
        partialSnd (Function.uncurry X) (t, n) = 1 := by
  have hXt : HasDerivAt (fun s ↦ X s n) (partialFst (Function.uncurry X) (t, n)) t :=
    (hX.differentiableAt_fst hU le_rfl htn).hasDerivAt
  have hev_t : (fun s ↦ N s (X s n)) =ᶠ[𝓝 t] fun _ ↦ n := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hU.mem_nhds htn)] with s hs using hinv (s, n) hs
  have h_eq_t := ((hasDerivAt_comp_graph_real hΩ hN hpΩ hXt).congr_of_eventuallyEq
    hev_t.symm).unique (hasDerivAt_const t n)
  have hXn : HasDerivAt (fun m ↦ X t m) (partialSnd (Function.uncurry X) (t, n)) n :=
    (hX.differentiableAt_snd hU le_rfl htn).hasDerivAt
  have hev_n : (fun m ↦ Function.uncurry N (t, X t m)) =ᶠ[𝓝 n] id := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hU.mem_nhds htn)] with m hm using hinv (t, m) hm
  have h_eq_n := ((hasDerivAt_comp_curve hΩ hN hpΩ (hasDerivAt_const n t)
    hXn).congr_of_eventuallyEq hev_n.symm).unique (hasDerivAt_id n)
  simp only [smul_eq_mul] at h_eq_n
  exact ⟨h_eq_t, by linear_combination h_eq_n⟩

/-- Explicit temporal derivative $\partial_t X(t, n) = -\partial_t N / \partial_x N$. -/
theorem hasDerivAt_remDistOfOrder_time {N X : ℝ → ℝ → ℝ} {U Ω : Set (ℝ × ℝ)} {t n : ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω)
    (hX : ContDiffOn ℝ 1 (Function.uncurry X) U) (htn : (t, n) ∈ U) (hpΩ : (t, X t n) ∈ Ω)
    (hinv : ∀ p ∈ U, N p.1 (X p.1 p.2) = p.2) :
    HasDerivAt (fun s ↦ X s n) (-partialFst (Function.uncurry N) (t, X t n) /
      partialSnd (Function.uncurry N) (t, X t n)) t := by
  obtain ⟨ht, hn⟩ := partial_remDistOfOrder_eq hU hΩ hN hX htn hpΩ hinv
  have hval : partialFst (Function.uncurry X) (t, n) =
      -partialFst (Function.uncurry N) (t, X t n) / partialSnd (Function.uncurry N) (t, X t n) :=
    eq_div_of_mul_eq (left_ne_zero_of_mul_eq_one hn) (by rw [mul_comm]; linarith)
  rw [← hval]; exact (hX.differentiableAt_fst hU le_rfl htn).hasDerivAt

/-- Explicit order derivative $\partial_n X(t, n) = (\partial_x N(t, X(t, n)))^{-1}$. -/
theorem hasDerivAt_remDistOfOrder_order {N X : ℝ → ℝ → ℝ} {U Ω : Set (ℝ × ℝ)} {t n : ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω)
    (hX : ContDiffOn ℝ 1 (Function.uncurry X) U) (htn : (t, n) ∈ U) (hpΩ : (t, X t n) ∈ Ω)
    (hinv : ∀ p ∈ U, N p.1 (X p.1 p.2) = p.2) :
    HasDerivAt (fun m ↦ X t m) (partialSnd (Function.uncurry N) (t, X t n))⁻¹ n := by
  obtain ⟨_, hn⟩ := partial_remDistOfOrder_eq hU hΩ hN hX htn hpΩ hinv
  rw [← eq_inv_of_mul_eq_one_right hn]; exact (hX.differentiableAt_snd hU le_rfl htn).hasDerivAt

/-- Equivalence between the $X$-model PDE and the $N$-model PDE along $x = X(t, n)$. -/
theorem pde_X_model_iff_pde_N_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {N X : ℝ → ℝ → ℝ} {U Ω : Set (ℝ × ℝ)} {t n : ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω)
    (hX : ContDiffOn ℝ 1 (Function.uncurry X) U) (htn : (t, n) ∈ U) (hpΩ : (t, X t n) ∈ Ω)
    (hinv : ∀ p ∈ U, N p.1 (X p.1 p.2) = p.2) :
    (partialFst (Function.uncurry X) (t, n) +
        enteringRate f φ t (X t n) * partialSnd (Function.uncurry X) (t, n) + v t = 0) ↔
      (partialFst (Function.uncurry N) (t, X t n) -
        v t * partialSnd (Function.uncurry N) (t, X t n) = enteringRate f φ t (X t n)) := by
  obtain ⟨ht, hn⟩ := partial_remDistOfOrder_eq hU hΩ hN hX htn hpΩ hinv
  have hNx_ne : partialSnd (Function.uncurry N) (t, X t n) ≠ 0 := left_ne_zero_of_mul_eq_one hn
  constructor <;> intro h
  · have hmul : partialSnd (Function.uncurry N) (t, X t n) *
        (partialFst (Function.uncurry X) (t, n) +
          enteringRate f φ t (X t n) * partialSnd (Function.uncurry X) (t, n) + v t) = 0 := by
      rw [h, mul_zero]
    linear_combination -hmul + ht + enteringRate f φ t (X t n) * hn
  · have hmul : partialSnd (Function.uncurry N) (t, X t n) *
        (partialFst (Function.uncurry X) (t, n) +
          enteringRate f φ t (X t n) * partialSnd (Function.uncurry X) (t, n) + v t) = 0 := by
      linear_combination -h + ht + enteringRate f φ t (X t n) * hn
    exact (mul_eq_zero.mp hmul).resolve_left hNx_ne

/-- Forward derivation of the $X$-model PDE from the $N$-model PDE. -/
theorem pde_X_model_of_pde_N_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {N X : ℝ → ℝ → ℝ} {U Ω : Set (ℝ × ℝ)} {t n : ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω)
    (hX : ContDiffOn ℝ 1 (Function.uncurry X) U) (htn : (t, n) ∈ U) (hpΩ : (t, X t n) ∈ Ω)
    (hinv : ∀ p ∈ U, N p.1 (X p.1 p.2) = p.2)
    (hN_pde : partialFst (Function.uncurry N) (t, X t n) -
      v t * partialSnd (Function.uncurry N) (t, X t n) = enteringRate f φ t (X t n)) :
    partialFst (Function.uncurry X) (t, n) +
      enteringRate f φ t (X t n) * partialSnd (Function.uncurry X) (t, n) + v t = 0 :=
  (pde_X_model_iff_pde_N_model hU hΩ hN hX htn hpΩ hinv).mpr hN_pde

/-- Converse derivation of the $N$-model PDE from the $X$-model PDE. -/
theorem pde_N_model_of_pde_X_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {N X : ℝ → ℝ → ℝ} {U Ω : Set (ℝ × ℝ)} {t n : ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω)
    (hX : ContDiffOn ℝ 1 (Function.uncurry X) U) (htn : (t, n) ∈ U) (hpΩ : (t, X t n) ∈ Ω)
    (hinv : ∀ p ∈ U, N p.1 (X p.1 p.2) = p.2)
    (hX_pde : partialFst (Function.uncurry X) (t, n) +
      enteringRate f φ t (X t n) * partialSnd (Function.uncurry X) (t, n) + v t = 0) :
    partialFst (Function.uncurry N) (t, X t n) -
      v t * partialSnd (Function.uncurry N) (t, X t n) = enteringRate f φ t (X t n) :=
  (pde_X_model_iff_pde_N_model hU hΩ hN hX htn hpΩ hinv).mp hX_pde

/-- Concrete $X$-model PDE for any local $C^1$ inverse of `cumulFlow F₀ f φ v`. -/
theorem pde_X_model_cumulFlow {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {X : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {T t n : ℝ} (hT : 0 ≤ T) (hU : IsOpen U)
    (htn : (t, n) ∈ U) (ht : t ∈ Ioo 0 T) (hF₀ : ContDiff ℝ 1 F₀)
    (hf : ContinuousOn f (Icc 0 T)) (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφx : ContinuousOn (partialSnd (Function.uncurry φ)) (Icc 0 T ×ˢ univ))
    (hφ_diff : ∀ s ∈ Icc 0 T, ∀ y : ℝ, DifferentiableAt ℝ (φ s) y)
    (hv : ContinuousOn v (Icc 0 T)) (hX : ContDiffOn ℝ 1 (Function.uncurry X) U)
    (hinv : ∀ p ∈ U, cumulFlow F₀ f φ v p.1 (X p.1 p.2) = p.2) :
    partialFst (Function.uncurry X) (t, n) +
      enteringRate f φ t (X t n) * partialSnd (Function.uncurry X) (t, n) + v t = 0 :=
  pde_X_model_of_pde_N_model hU (isOpen_Ioo.prod isOpen_univ)
    (contDiffOn_cumulFlow hT hF₀ hf hφ hφx hφ_diff hv) hX htn ⟨ht, trivial⟩ hinv
    (pde_cumulFlow_lemma hT ht ((hF₀.differentiable one_ne_zero) _) hf hφ hφx hφ_diff hv)

/-- Boundary closure $G(t) = n \iff X(t, n) = 0$ on the locally invertible domain. -/
theorem completedTrips_iff_remDistOfOrder_eq_zero {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {v : ℝ → ℝ} {X : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {V : Set ℝ} {t n : ℝ}
    (huniq : ∀ s m x, (s, m) ∈ U → x ∈ V → (cumulFlow F₀ f φ v s x = m ↔ X s m = x))
    (htn : (t, n) ∈ U) (h0 : (0 : ℝ) ∈ V) :
    completedTrips F₀ f φ v t = n ↔ X t n = 0 := by
  simpa [completedTrips_apply] using huniq t n 0 htn h0

/-- Active trips closure $\lambda(t) = F(t) - G_t$ when $X(t, G_t) = 0$. -/
theorem activeTrips_of_remDistOfOrder {F₀_inf : ℝ} {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {v : ℝ → ℝ} {X : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {V : Set ℝ} {t G_t : ℝ}
    (huniq : ∀ s m x, (s, m) ∈ U → x ∈ V → (cumulFlow F₀ f φ v s x = m ↔ X s m = x))
    (htG : (t, G_t) ∈ U) (h0 : (0 : ℝ) ∈ V) (hX0 : X t G_t = 0) :
    activeTrips F₀_inf F₀ f φ v t = totalEntering F₀_inf f t - G_t := by
  rw [activeTrips_apply, (completedTrips_iff_remDistOfOrder_eq_zero huniq htG h0).mpr hX0]

/-- Speed closure $v(t) = V((F(t) - G_t) / L)$ in $(t, n)$ coordinates under NFD closure. -/
theorem speed_of_remDistOfOrder {V_nfd : ℝ → ℝ} {L F₀_inf : ℝ} {F₀ f : ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {X : ℝ → ℝ → ℝ} {I : Set ℝ} {U : Set (ℝ × ℝ)}
    {V_dom : Set ℝ} {t G_t : ℝ} (hNFD : IsNFDClosed V_nfd L F₀_inf F₀ f φ v I) (ht : t ∈ I)
    (huniq : ∀ s m x, (s, m) ∈ U → x ∈ V_dom → (cumulFlow F₀ f φ v s x = m ↔ X s m = x))
    (htG : (t, G_t) ∈ U) (h0 : (0 : ℝ) ∈ V_dom) (hX0 : X t G_t = 0) :
    v t = V_nfd ((totalEntering F₀_inf f t - G_t) / L) := by
  rw [hNFD t ht, activeTrips_of_remDistOfOrder huniq htG h0 hX0]

/-! ### 3. Equivalent $T$-Model in $(n, x)$ Coordinates -/

/-- Implicit differentiation identities for $N(T(n, x), x) = n$ on an open set $U$. -/
theorem partial_timeOfOrder_eq {N T : ℝ → ℝ → ℝ} {U Ω : Set (ℝ × ℝ)} {n x : ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω)
    (hT : ContDiffOn ℝ 1 (Function.uncurry T) U) (hnx : (n, x) ∈ U) (hpΩ : (T n x, x) ∈ Ω)
    (hinv : ∀ p ∈ U, N (T p.1 p.2) p.2 = p.1) :
    partialFst (Function.uncurry N) (T n x, x) * partialFst (Function.uncurry T) (n, x) = 1 ∧
      partialFst (Function.uncurry N) (T n x, x) * partialSnd (Function.uncurry T) (n, x) +
        partialSnd (Function.uncurry N) (T n x, x) = 0 := by
  have hTn : HasDerivAt (fun m ↦ T m x) (partialFst (Function.uncurry T) (n, x)) n :=
    (hT.differentiableAt_fst hU le_rfl hnx).hasDerivAt
  have hev_n : (fun m ↦ Function.uncurry N (T m x, x)) =ᶠ[𝓝 n] id := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hnx)] with m hm using hinv (m, x) hm
  have h_eq_n := ((hasDerivAt_comp_curve hΩ hN hpΩ hTn (hasDerivAt_const n
    x)).congr_of_eventuallyEq hev_n.symm).unique (hasDerivAt_id n)
  simp only [smul_eq_mul] at h_eq_n
  have hTx : HasDerivAt (fun y ↦ T n y) (partialSnd (Function.uncurry T) (n, x)) x :=
    (hT.differentiableAt_snd hU le_rfl hnx).hasDerivAt
  have hev_x : (fun y ↦ Function.uncurry N (T n y, y)) =ᶠ[𝓝 x] fun _ ↦ n := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hnx)] with y hy using hinv (n, y) hy
  have h_eq_x := ((hasDerivAt_comp_curve hΩ hN hpΩ hTx (hasDerivAt_id'
    x)).congr_of_eventuallyEq hev_x.symm).unique (hasDerivAt_const x n)
  simp only [smul_eq_mul] at h_eq_x
  exact ⟨by linear_combination h_eq_n, by linear_combination h_eq_x⟩

/-- Explicit order derivative $\partial_n T(n, x) = (\partial_t N(T(n, x), x))^{-1}$. -/
theorem hasDerivAt_timeOfOrder_order {N T : ℝ → ℝ → ℝ} {U Ω : Set (ℝ × ℝ)} {n x : ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω)
    (hT : ContDiffOn ℝ 1 (Function.uncurry T) U) (hnx : (n, x) ∈ U) (hpΩ : (T n x, x) ∈ Ω)
    (hinv : ∀ p ∈ U, N (T p.1 p.2) p.2 = p.1) :
    HasDerivAt (fun m ↦ T m x) (partialFst (Function.uncurry N) (T n x, x))⁻¹ n := by
  obtain ⟨hn, _⟩ := partial_timeOfOrder_eq hU hΩ hN hT hnx hpΩ hinv
  rw [← eq_inv_of_mul_eq_one_right hn]; exact (hT.differentiableAt_fst hU le_rfl hnx).hasDerivAt

/-- Explicit spatial derivative $\partial_x T(n, x) = -\partial_x N / \partial_t N$. -/
theorem hasDerivAt_timeOfOrder_space {N T : ℝ → ℝ → ℝ} {U Ω : Set (ℝ × ℝ)} {n x : ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω)
    (hT : ContDiffOn ℝ 1 (Function.uncurry T) U) (hnx : (n, x) ∈ U) (hpΩ : (T n x, x) ∈ Ω)
    (hinv : ∀ p ∈ U, N (T p.1 p.2) p.2 = p.1) :
    HasDerivAt (fun y ↦ T n y) (-partialSnd (Function.uncurry N) (T n x, x) /
      partialFst (Function.uncurry N) (T n x, x)) x := by
  obtain ⟨hn, hx⟩ := partial_timeOfOrder_eq hU hΩ hN hT hnx hpΩ hinv
  have hval : partialSnd (Function.uncurry T) (n, x) =
      -partialSnd (Function.uncurry N) (T n x, x) / partialFst (Function.uncurry N) (T n x, x) :=
    eq_div_of_mul_eq (left_ne_zero_of_mul_eq_one hn) (by rw [mul_comm]; linarith)
  rw [← hval]; exact (hT.differentiableAt_snd hU le_rfl hnx).hasDerivAt

/-- Equivalence between the $T$-model PDE and the $N$-model PDE along $t = T(n, x)$. -/
theorem pde_T_model_iff_pde_N_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {N T : ℝ → ℝ → ℝ} {U Ω : Set (ℝ × ℝ)} {n x : ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω)
    (hT : ContDiffOn ℝ 1 (Function.uncurry T) U) (hnx : (n, x) ∈ U) (hpΩ : (T n x, x) ∈ Ω)
    (hinv : ∀ p ∈ U, N (T p.1 p.2) p.2 = p.1) :
    (enteringRate f φ (T n x) x * partialFst (Function.uncurry T) (n, x) -
        v (T n x) * partialSnd (Function.uncurry T) (n, x) = 1) ↔
      (partialFst (Function.uncurry N) (T n x, x) -
        v (T n x) * partialSnd (Function.uncurry N) (T n x, x) = enteringRate f φ (T n x) x) := by
  obtain ⟨hn, hx⟩ := partial_timeOfOrder_eq hU hΩ hN hT hnx hpΩ hinv
  have hNt_ne : partialFst (Function.uncurry N) (T n x, x) ≠ 0 := left_ne_zero_of_mul_eq_one hn
  constructor <;> intro h
  · have hmul : partialFst (Function.uncurry N) (T n x, x) *
        (enteringRate f φ (T n x) x * partialFst (Function.uncurry T) (n, x) -
          v (T n x) * partialSnd (Function.uncurry T) (n, x) - 1) = 0 := by
      rw [sub_eq_zero.mpr h, mul_zero]
    linear_combination -hmul + enteringRate f φ (T n x) x * hn - v (T n x) * hx
  · have hmul : partialFst (Function.uncurry N) (T n x, x) *
        (enteringRate f φ (T n x) x * partialFst (Function.uncurry T) (n, x) -
          v (T n x) * partialSnd (Function.uncurry T) (n, x) - 1) = 0 := by
      linear_combination -h + enteringRate f φ (T n x) x * hn - v (T n x) * hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hNt_ne)

/-- Forward derivation of the $T$-model PDE from the $N$-model PDE. -/
theorem pde_T_model_of_pde_N_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {N T : ℝ → ℝ → ℝ} {U Ω : Set (ℝ × ℝ)} {n x : ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω)
    (hT : ContDiffOn ℝ 1 (Function.uncurry T) U) (hnx : (n, x) ∈ U) (hpΩ : (T n x, x) ∈ Ω)
    (hinv : ∀ p ∈ U, N (T p.1 p.2) p.2 = p.1)
    (hN_pde : partialFst (Function.uncurry N) (T n x, x) -
      v (T n x) * partialSnd (Function.uncurry N) (T n x, x) = enteringRate f φ (T n x) x) :
    enteringRate f φ (T n x) x * partialFst (Function.uncurry T) (n, x) -
      v (T n x) * partialSnd (Function.uncurry T) (n, x) = 1 :=
  (pde_T_model_iff_pde_N_model hU hΩ hN hT hnx hpΩ hinv).mpr hN_pde

/-- Converse derivation of the $N$-model PDE from the $T$-model PDE. -/
theorem pde_N_model_of_pde_T_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {N T : ℝ → ℝ → ℝ} {U Ω : Set (ℝ × ℝ)} {n x : ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω)
    (hT : ContDiffOn ℝ 1 (Function.uncurry T) U) (hnx : (n, x) ∈ U) (hpΩ : (T n x, x) ∈ Ω)
    (hinv : ∀ p ∈ U, N (T p.1 p.2) p.2 = p.1)
    (hT_pde : enteringRate f φ (T n x) x * partialFst (Function.uncurry T) (n, x) -
      v (T n x) * partialSnd (Function.uncurry T) (n, x) = 1) :
    partialFst (Function.uncurry N) (T n x, x) -
      v (T n x) * partialSnd (Function.uncurry N) (T n x, x) = enteringRate f φ (T n x) x :=
  (pde_T_model_iff_pde_N_model hU hΩ hN hT hnx hpΩ hinv).mp hT_pde

/-- Concrete $T$-model PDE for any local $C^1$ inverse of `cumulFlow F₀ f φ v`. -/
theorem pde_T_model_cumulFlow {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T_map : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {T_end n x : ℝ} (hT_end : 0 ≤ T_end) (hU : IsOpen U)
    (hnx : (n, x) ∈ U) (ht : T_map n x ∈ Ioo 0 T_end) (hF₀ : ContDiff ℝ 1 F₀)
    (hf : ContinuousOn f (Icc 0 T_end))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T_end ×ˢ univ))
    (hφx : ContinuousOn (partialSnd (Function.uncurry φ)) (Icc 0 T_end ×ˢ univ))
    (hφ_diff : ∀ s ∈ Icc 0 T_end, ∀ y : ℝ, DifferentiableAt ℝ (φ s) y)
    (hv : ContinuousOn v (Icc 0 T_end)) (hT_map : ContDiffOn ℝ 1 (Function.uncurry T_map) U)
    (hinv : ∀ p ∈ U, cumulFlow F₀ f φ v (T_map p.1 p.2) p.2 = p.1) :
    enteringRate f φ (T_map n x) x * partialFst (Function.uncurry T_map) (n, x) -
      v (T_map n x) * partialSnd (Function.uncurry T_map) (n, x) = 1 :=
  pde_T_model_of_pde_N_model hU (isOpen_Ioo.prod isOpen_univ)
    (contDiffOn_cumulFlow hT_end hF₀ hf hφ hφx hφ_diff hv) hT_map hnx ⟨ht, trivial⟩ hinv
    (pde_cumulFlow_lemma hT_end ht ((hF₀.differentiable one_ne_zero) _) hf hφ hφx hφ_diff hv)

/-- Completed-trips closure $G(T(n, x)) = N(T(n, x), 0)$. -/
theorem completedTrips_at_timeOfOrder (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (T_map : ℝ → ℝ → ℝ) (n x : ℝ) :
    completedTrips F₀ f φ v (T_map n x) = cumulFlow F₀ f φ v (T_map n x) 0 := by rfl

/-- Active-trips closure $\lambda(T(n, x)) = F(T(n, x)) - G(T(n, x))$. -/
theorem activeTrips_at_timeOfOrder (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (v : ℝ → ℝ) (T_map : ℝ → ℝ → ℝ) (n x : ℝ) :
    activeTrips F₀_inf F₀ f φ v (T_map n x) =
      totalEntering F₀_inf f (T_map n x) - completedTrips F₀ f φ v (T_map n x) := by rfl

/-- Speed closure $v(T(n, x)) = V(\lambda(T(n, x)) / L)$ under NFD closure. -/
theorem speed_at_timeOfOrder {V : ℝ → ℝ} {L F₀_inf : ℝ} {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {v : ℝ → ℝ} {T_map : ℝ → ℝ → ℝ} {I : Set ℝ} {n x : ℝ}
    (hNFD : IsNFDClosed V L F₀_inf F₀ f φ v I) (ht : T_map n x ∈ I) :
    v (T_map n x) = V (activeTrips F₀_inf F₀ f φ v (T_map n x) / L) :=
  hNFD (T_map n x) ht

/-! ### 4. Remaining Inverse-Coordinate Formulations of Figure 3 -/

private theorem hasDerivAt_fun_add {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s + g s) (f' + g') t :=
  (hf.add hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Network travel-distance surface $Z(n, x) = z(T(n, x))$ in $(n, x)$ coordinates. -/
def travelDistOfOrder (v : ℝ → ℝ) (T_map : ℝ → ℝ → ℝ) (n x : ℝ) : ℝ :=
  networkTravelDist v (T_map n x)

theorem travelDistOfOrder_def (v : ℝ → ℝ) (T_map : ℝ → ℝ → ℝ) :
    travelDistOfOrder v T_map = fun n x ↦ networkTravelDist v (T_map n x) := by rfl

@[simp] theorem travelDistOfOrder_apply (v : ℝ → ℝ) (T_map : ℝ → ℝ → ℝ) (n x : ℝ) :
    travelDistOfOrder v T_map n x = networkTravelDist v (T_map n x) := by rfl

/-- Equivalence of the $Z$-model PDE in $(n, x)$ coordinates with the $T$-model PDE. -/
theorem pde_Z_nx_model_iff_pde_T_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T_map : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {T_end n x : ℝ}
    (hT_end : 0 ≤ T_end) (hU : IsOpen U) (hnx : (n, x) ∈ U)
    (hv : ContinuousOn v (Icc 0 T_end)) (hv_pos : ∀ s ∈ Ioo 0 T_end, 0 < v s)
    (hT_mem : T_map n x ∈ Ioo 0 T_end) (hT_map : ContDiffOn ℝ 1 (Function.uncurry T_map) U) :
    (enteringRate f φ (travelTime v T_end (travelDistOfOrder v T_map n x)) x /
        v (travelTime v T_end (travelDistOfOrder v T_map n x)) *
          partialFst (Function.uncurry (travelDistOfOrder v T_map)) (n, x) -
        partialSnd (Function.uncurry (travelDistOfOrder v T_map)) (n, x) = 1) ↔
      (enteringRate f φ (T_map n x) x * partialFst (Function.uncurry T_map) (n, x) -
        v (T_map n x) * partialSnd (Function.uncurry T_map) (n, x) = 1) := by
  have hz_d := hasDerivAt_networkTravelDist hT_end hv hT_mem
  have hZn : partialFst (Function.uncurry (travelDistOfOrder v T_map)) (n, x) =
      v (T_map n x) * partialFst (Function.uncurry T_map) (n, x) := by
    rw [partialFst_def]
    exact (hz_d.comp n (hT_map.differentiableAt_fst hU le_rfl hnx).hasDerivAt).deriv
  have hZx : partialSnd (Function.uncurry (travelDistOfOrder v T_map)) (n, x) =
      v (T_map n x) * partialSnd (Function.uncurry T_map) (n, x) := by
    rw [partialSnd_def]
    exact (hz_d.comp x (hT_map.differentiableAt_snd hU le_rfl hnx).hasDerivAt).deriv
  have hτ := travelTime_networkTravelDist_eq hT_end hv hv_pos (Ioo_subset_Icc_self hT_mem)
  have hv_ne : v (T_map n x) ≠ 0 := (hv_pos _ hT_mem).ne'
  have hcancel : enteringRate f φ (T_map n x) x / v (T_map n x) *
      (v (T_map n x) * partialFst (Function.uncurry T_map) (n, x)) =
      enteringRate f φ (T_map n x) x * partialFst (Function.uncurry T_map) (n, x) := by
    field_simp [hv_ne]
  rw [hZn, hZx, travelDistOfOrder_apply, hτ, hcancel]

/-- Forward form of the $Z$-model PDE in $(n, x)$ coordinates. -/
theorem pde_Z_nx_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T_map : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {T_end n x : ℝ}
    (hT_end : 0 ≤ T_end) (hU : IsOpen U) (hnx : (n, x) ∈ U)
    (hv : ContinuousOn v (Icc 0 T_end)) (hv_pos : ∀ s ∈ Ioo 0 T_end, 0 < v s)
    (hT_mem : T_map n x ∈ Ioo 0 T_end) (hT_map : ContDiffOn ℝ 1 (Function.uncurry T_map) U)
    (hT_pde : enteringRate f φ (T_map n x) x * partialFst (Function.uncurry T_map) (n, x) -
      v (T_map n x) * partialSnd (Function.uncurry T_map) (n, x) = 1) :
    enteringRate f φ (travelTime v T_end (travelDistOfOrder v T_map n x)) x /
        v (travelTime v T_end (travelDistOfOrder v T_map n x)) *
          partialFst (Function.uncurry (travelDistOfOrder v T_map)) (n, x) -
        partialSnd (Function.uncurry (travelDistOfOrder v T_map)) (n, x) = 1 :=
  (pde_Z_nx_model_iff_pde_T_model hT_end hU hnx hv hv_pos hT_mem hT_map).mpr hT_pde

/-- Remaining distance $X(\tau(z), n)$ in $(z, n)$ coordinates. -/
def remDistZOfOrder (v : ℝ → ℝ) (T_end : ℝ) (X : ℝ → ℝ → ℝ) (z₀ n : ℝ) : ℝ :=
  X (travelTime v T_end z₀) n

theorem remDistZOfOrder_def (v : ℝ → ℝ) (T_end : ℝ) (X : ℝ → ℝ → ℝ) :
    remDistZOfOrder v T_end X = fun z₀ n ↦ X (travelTime v T_end z₀) n := by rfl

@[simp] theorem remDistZOfOrder_apply (v : ℝ → ℝ) (T_end : ℝ) (X : ℝ → ℝ → ℝ) (z₀ n : ℝ) :
    remDistZOfOrder v T_end X z₀ n = X (travelTime v T_end z₀) n := by rfl

/-- Equivalence of the $X$-model PDE in $(z, n)$ coordinates with the $(t, n)$ $X$-model PDE. -/
theorem pde_X_zn_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {X : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {T_end z₀ n : ℝ} (hT_end : 0 ≤ T_end) (hU : IsOpen U)
    (hv : ContinuousOn v (Icc 0 T_end)) (hv_pos : ∀ s ∈ Ioo 0 T_end, 0 < v s)
    (hz₀ : z₀ ∈ Ioo 0 (networkTravelDist v T_end))
    (hτ_mem : (travelTime v T_end z₀, n) ∈ U) (hX : ContDiffOn ℝ 1 (Function.uncurry X) U) :
    (partialFst (Function.uncurry (remDistZOfOrder v T_end X)) (z₀, n) +
        (enteringRate f φ (travelTime v T_end z₀) (remDistZOfOrder v T_end X z₀ n) /
          v (travelTime v T_end z₀)) *
          partialSnd (Function.uncurry (remDistZOfOrder v T_end X)) (z₀, n) + 1 = 0) ↔
      (partialFst (Function.uncurry X) (travelTime v T_end z₀, n) +
        enteringRate f φ (travelTime v T_end z₀) (X (travelTime v T_end z₀) n) *
          partialSnd (Function.uncurry X) (travelTime v T_end z₀, n) +
          v (travelTime v T_end z₀) = 0) := by
  have hXz : partialFst (Function.uncurry (remDistZOfOrder v T_end X)) (z₀, n) =
      (v (travelTime v T_end z₀))⁻¹ *
        partialFst (Function.uncurry X) (travelTime v T_end z₀, n) := by
    rw [partialFst_def, mul_comm]
    exact ((hX.differentiableAt_fst hU le_rfl hτ_mem).hasDerivAt.comp z₀
      (hasDerivAt_travelTime hT_end hv hv_pos hz₀)).deriv
  have hXn : partialSnd (Function.uncurry (remDistZOfOrder v T_end X)) (z₀, n) =
      partialSnd (Function.uncurry X) (travelTime v T_end z₀, n) := by simp [partialSnd_def]
  have hv_ne : v (travelTime v T_end z₀) ≠ 0 :=
    (hv_pos _ (travelTime_mem_Ioo hT_end hv hv_pos hz₀)).ne'
  rw [hXz, hXn, remDistZOfOrder_apply]
  constructor <;> intro h
  · have hmul := congr_arg (v (travelTime v T_end z₀) * ·) h
    simp only [mul_zero] at hmul; field_simp [hv_ne] at hmul; linarith
  · field_simp [hv_ne]; linarith

/-- Characteristic distance $\Theta(t, n) = X(t, n) + z(t)$ in $(t, n)$ coordinates. -/
def charDistOfOrderTN (v : ℝ → ℝ) (X : ℝ → ℝ → ℝ) (t n : ℝ) : ℝ := X t n + networkTravelDist v t

theorem charDistOfOrderTN_def (v : ℝ → ℝ) (X : ℝ → ℝ → ℝ) :
    charDistOfOrderTN v X = fun t n ↦ X t n + networkTravelDist v t := by rfl

@[simp] theorem charDistOfOrderTN_apply (v : ℝ → ℝ) (X : ℝ → ℝ → ℝ) (t n : ℝ) :
    charDistOfOrderTN v X t n = X t n + networkTravelDist v t := by rfl

/-- Equivalence of the $\Theta$-model PDE in $(t, n)$ coordinates with the $X$-model PDE. -/
theorem pde_Theta_tn_model_iff_pde_X_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {X : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {T_end t n : ℝ}
    (hT_end : 0 ≤ T_end) (hU : IsOpen U) (htn : (t, n) ∈ U)
    (hv : ContinuousOn v (Icc 0 T_end)) (ht : t ∈ Ioo 0 T_end)
    (hX : ContDiffOn ℝ 1 (Function.uncurry X) U) :
    (partialFst (Function.uncurry (charDistOfOrderTN v X)) (t, n) +
        enteringRate f φ t (charDistOfOrderTN v X t n - networkTravelDist v t) *
          partialSnd (Function.uncurry (charDistOfOrderTN v X)) (t, n) = 0) ↔
      (partialFst (Function.uncurry X) (t, n) +
        enteringRate f φ t (X t n) * partialSnd (Function.uncurry X) (t, n) + v t = 0) := by
  have hΘt : partialFst (Function.uncurry (charDistOfOrderTN v X)) (t, n) =
      partialFst (Function.uncurry X) (t, n) + v t := by
    rw [partialFst_def]
    exact (hasDerivAt_fun_add (hX.differentiableAt_fst hU le_rfl htn).hasDerivAt
      (hasDerivAt_networkTravelDist hT_end hv ht)).deriv
  have hΘn : partialSnd (Function.uncurry (charDistOfOrderTN v X)) (t, n) =
      partialSnd (Function.uncurry X) (t, n) := by
    rw [partialSnd_def]
    exact ((hX.differentiableAt_snd hU le_rfl htn).hasDerivAt.add_const
      (networkTravelDist v t)).deriv
  rw [hΘt, hΘn, charDistOfOrderTN_apply, add_sub_cancel_right]
  constructor <;> intro h <;> linarith

/-- Forward form of the $\Theta$-model PDE in $(t, n)$ coordinates. -/
theorem pde_Theta_tn_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {X : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {T_end t n : ℝ}
    (hT_end : 0 ≤ T_end) (hU : IsOpen U) (htn : (t, n) ∈ U)
    (hv : ContinuousOn v (Icc 0 T_end)) (ht : t ∈ Ioo 0 T_end)
    (hX : ContDiffOn ℝ 1 (Function.uncurry X) U)
    (hX_pde : partialFst (Function.uncurry X) (t, n) +
      enteringRate f φ t (X t n) * partialSnd (Function.uncurry X) (t, n) + v t = 0) :
    partialFst (Function.uncurry (charDistOfOrderTN v X)) (t, n) +
      enteringRate f φ t (charDistOfOrderTN v X t n - networkTravelDist v t) *
        partialSnd (Function.uncurry (charDistOfOrderTN v X)) (t, n) = 0 :=
  (pde_Theta_tn_model_iff_pde_X_model hT_end hU htn hv ht hX).mpr hX_pde

/-- Characteristic distance $\check\Theta(z, n) = z + X(\tau(z), n)$ in $(z, n)$ coordinates. -/
def charDistOfOrderZN (v : ℝ → ℝ) (T_end : ℝ) (X : ℝ → ℝ → ℝ) (z₀ n : ℝ) : ℝ :=
  z₀ + X (travelTime v T_end z₀) n

theorem charDistOfOrderZN_def (v : ℝ → ℝ) (T_end : ℝ) (X : ℝ → ℝ → ℝ) :
    charDistOfOrderZN v T_end X = fun z₀ n ↦ z₀ + X (travelTime v T_end z₀) n := by rfl

@[simp] theorem charDistOfOrderZN_apply (v : ℝ → ℝ) (T_end : ℝ) (X : ℝ → ℝ → ℝ) (z₀ n : ℝ) :
    charDistOfOrderZN v T_end X z₀ n = z₀ + X (travelTime v T_end z₀) n := by rfl

/-- Equivalence of the $\Theta$-model PDE in $(z, n)$ coordinates with the $X$-model PDE. -/
theorem pde_Theta_zn_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {X : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {T_end z₀ n : ℝ} (hT_end : 0 ≤ T_end) (hU : IsOpen U)
    (hv : ContinuousOn v (Icc 0 T_end)) (hv_pos : ∀ s ∈ Ioo 0 T_end, 0 < v s)
    (hz₀ : z₀ ∈ Ioo 0 (networkTravelDist v T_end))
    (hτ_mem : (travelTime v T_end z₀, n) ∈ U) (hX : ContDiffOn ℝ 1 (Function.uncurry X) U) :
    (partialFst (Function.uncurry (charDistOfOrderZN v T_end X)) (z₀, n) +
        (enteringRate f φ (travelTime v T_end z₀) (charDistOfOrderZN v T_end X z₀ n - z₀) /
          v (travelTime v T_end z₀)) *
          partialSnd (Function.uncurry (charDistOfOrderZN v T_end X)) (z₀, n) = 0) ↔
      (partialFst (Function.uncurry X) (travelTime v T_end z₀, n) +
        enteringRate f φ (travelTime v T_end z₀) (X (travelTime v T_end z₀) n) *
          partialSnd (Function.uncurry X) (travelTime v T_end z₀, n) +
          v (travelTime v T_end z₀) = 0) := by
  have hΘz : partialFst (Function.uncurry (charDistOfOrderZN v T_end X)) (z₀, n) =
      1 + (v (travelTime v T_end z₀))⁻¹ *
        partialFst (Function.uncurry X) (travelTime v T_end z₀, n) := by
    rw [partialFst_def, mul_comm]
    exact (hasDerivAt_fun_add (hasDerivAt_id' z₀)
      ((hX.differentiableAt_fst hU le_rfl hτ_mem).hasDerivAt.comp z₀
        (hasDerivAt_travelTime hT_end hv hv_pos hz₀))).deriv
  have hΘn : partialSnd (Function.uncurry (charDistOfOrderZN v T_end X)) (z₀, n) =
      partialSnd (Function.uncurry X) (travelTime v T_end z₀, n) := by
    rw [partialSnd_def]
    exact ((hX.differentiableAt_snd hU le_rfl hτ_mem).hasDerivAt.const_add z₀).deriv
  have hv_ne : v (travelTime v T_end z₀) ≠ 0 :=
    (hv_pos _ (travelTime_mem_Ioo hT_end hv hv_pos hz₀)).ne'
  rw [hΘz, hΘn, charDistOfOrderZN_apply, add_sub_cancel_left]
  constructor <;> intro h
  · have hmul := congr_arg (v (travelTime v T_end z₀) * ·) h
    simp only [mul_zero] at hmul; field_simp [hv_ne] at hmul; linarith
  · field_simp [hv_ne]; linarith

/-- Characteristic distance $\hat\Theta(x, n) = x + z(T(n, x))$ in $(x, n)$ coordinates. -/
def charDistOfOrderXN (v : ℝ → ℝ) (T_map : ℝ → ℝ → ℝ) (x n : ℝ) : ℝ :=
  x + networkTravelDist v (T_map n x)

theorem charDistOfOrderXN_def (v : ℝ → ℝ) (T_map : ℝ → ℝ → ℝ) :
    charDistOfOrderXN v T_map = fun x n ↦ x + networkTravelDist v (T_map n x) := by rfl

@[simp] theorem charDistOfOrderXN_apply (v : ℝ → ℝ) (T_map : ℝ → ℝ → ℝ) (x n : ℝ) :
    charDistOfOrderXN v T_map x n = x + networkTravelDist v (T_map n x) := by rfl

/-- Equivalence of the $\Theta$-model PDE in $(x, n)$ coordinates with the $T$-model PDE. -/
theorem pde_Theta_xn_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T_map : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {T_end x n : ℝ}
    (hT_end : 0 ≤ T_end) (hU : IsOpen U) (hnx : (n, x) ∈ U)
    (hv : ContinuousOn v (Icc 0 T_end)) (hv_pos : ∀ s ∈ Ioo 0 T_end, 0 < v s)
    (hT_mem : T_map n x ∈ Ioo 0 T_end) (hT_map : ContDiffOn ℝ 1 (Function.uncurry T_map) U) :
    ((enteringRate f φ (travelTime v T_end (charDistOfOrderXN v T_map x n - x)) x /
        v (travelTime v T_end (charDistOfOrderXN v T_map x n - x))) *
          partialSnd (Function.uncurry (charDistOfOrderXN v T_map)) (x, n) -
        partialFst (Function.uncurry (charDistOfOrderXN v T_map)) (x, n) = 0) ↔
      (enteringRate f φ (T_map n x) x * partialFst (Function.uncurry T_map) (n, x) -
        v (T_map n x) * partialSnd (Function.uncurry T_map) (n, x) = 1) := by
  have hz_d := hasDerivAt_networkTravelDist hT_end hv hT_mem
  have hΘx : partialFst (Function.uncurry (charDistOfOrderXN v T_map)) (x, n) =
      1 + v (T_map n x) * partialSnd (Function.uncurry T_map) (n, x) := by
    rw [partialFst_def]
    exact (hasDerivAt_fun_add (hasDerivAt_id' x)
      (hz_d.comp x (hT_map.differentiableAt_snd hU le_rfl hnx).hasDerivAt)).deriv
  have hΘn : partialSnd (Function.uncurry (charDistOfOrderXN v T_map)) (x, n) =
      v (T_map n x) * partialFst (Function.uncurry T_map) (n, x) := by
    rw [partialSnd_def]
    exact ((hz_d.comp n (hT_map.differentiableAt_fst hU le_rfl hnx).hasDerivAt).const_add x).deriv
  have hτ : travelTime v T_end (charDistOfOrderXN v T_map x n - x) = T_map n x := by
    rw [charDistOfOrderXN_apply, add_sub_cancel_left]
    exact travelTime_networkTravelDist_eq hT_end hv hv_pos (Ioo_subset_Icc_self hT_mem)
  have hv_ne : v (T_map n x) ≠ 0 := (hv_pos _ hT_mem).ne'
  have hcancel : enteringRate f φ (T_map n x) x / v (T_map n x) *
      (v (T_map n x) * partialFst (Function.uncurry T_map) (n, x)) =
      enteringRate f φ (T_map n x) x * partialFst (Function.uncurry T_map) (n, x) := by
    field_simp [hv_ne]
  rw [hΘx, hΘn, hτ, hcancel]
  constructor <;> intro h <;> linarith

/-- Local IFT existence of $\tilde T(n, \theta)$ solving
$N(\tilde T(n, \theta), \theta - z(\tilde T(n, \theta))) = n$ near $(t_0, \theta_0)$. -/
theorem exists_local_timeOfOrderChar {N : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {T_end t₀ x₀ n₀ : ℝ} (hT_end : 0 ≤ T_end) (hΩ : IsOpen Ω)
    (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω)
    (hv : ContinuousOn v (Icc 0 T_end)) (ht₀ : t₀ ∈ Ioo 0 T_end)
    (hp₀ : (t₀, x₀) ∈ Ω) (hval : N t₀ x₀ = n₀)
    (hchar_ne : partialFst (Function.uncurry N) (t₀, x₀) -
      v t₀ * partialSnd (Function.uncurry N) (t₀, x₀) ≠ 0) :
    ∃ (U : Set (ℝ × ℝ)) (V : Set ℝ) (T_tilde : ℝ → ℝ → ℝ),
      IsOpen U ∧ IsOpen V ∧ (n₀, x₀ + networkTravelDist v t₀) ∈ U ∧ t₀ ∈ V ∧
      ContDiffOn ℝ 1 (Function.uncurry T_tilde) U ∧
      T_tilde n₀ (x₀ + networkTravelDist v t₀) = t₀ ∧
      (∀ p ∈ U, T_tilde p.1 p.2 ∈ Ioo 0 T_end ∧
        (T_tilde p.1 p.2, p.2 - networkTravelDist v (T_tilde p.1 p.2)) ∈ Ω ∧
        T_tilde p.1 p.2 ∈ V ∧
        N (T_tilde p.1 p.2) (p.2 - networkTravelDist v (T_tilde p.1 p.2)) = p.1) := by
  let θ₀ : ℝ := x₀ + networkTravelDist v t₀
  let M : ℝ → ℝ → ℝ := fun θ t ↦ N t (θ - networkTravelDist v t)
  let ΩM : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.2 ∈ Ioo 0 T_end ∧ (p.2, p.1 - networkTravelDist v p.2) ∈ Ω}
  have hz_cd := contDiffOn_networkTravelDist hT_end hv
  have hΩM : IsOpen ΩM := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, p.1 - networkTravelDist v p.2))
        (univ ×ˢ Ioo 0 T_end) := continuousOn_snd.prodMk
      (continuousOn_fst.sub (hz_cd.continuousOn.comp continuousOn_snd fun _ h ↦ h.2))
    convert hmap.isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo) hΩ using 1
    ext ⟨θ, t⟩; simp [ΩM, and_comm]
  have hmap_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (p.2, p.1 - networkTravelDist v p.2)) ΩM :=
    contDiffOn_snd.prodMk (contDiffOn_fst.sub (hz_cd.comp contDiffOn_snd fun _ h ↦ h.1))
  have hM_cd : ContDiffOn ℝ 1 (Function.uncurry M) ΩM := hN.comp hmap_cd fun _ h ↦ h.2
  have hM_deriv : partialSnd (Function.uncurry M) (θ₀, t₀) ≠ 0 := by
    have hcomp := hasDerivAt_comp_curve hΩ hN (by simpa [θ₀] using hp₀) (hasDerivAt_id t₀)
      ((hasDerivAt_const t₀ θ₀).sub (hasDerivAt_networkTravelDist hT_end hv ht₀))
    have hM_eq : partialSnd (Function.uncurry M) (θ₀, t₀) =
        partialFst (Function.uncurry N) (t₀, x₀) -
          v t₀ * partialSnd (Function.uncurry N) (t₀, x₀) := by
      simpa [M, θ₀, partialSnd_def, smul_eq_mul, mul_comm, sub_eq_add_neg] using hcomp.deriv
    rwa [hM_eq]
  obtain ⟨U₀, V, T₀, hU₀, hV, hθn, ht₀V, hT₀_cd, hT₀_self, hT₀_mem, _⟩ :=
    exists_local_implicit_of_partialSnd hΩM hM_cd ⟨ht₀, by simpa [θ₀] using hp₀⟩
      (by simpa [M, θ₀] using hval) hM_deriv
  refine ⟨Prod.swap ⁻¹' U₀, V, fun n θ ↦ T₀ θ n, hU₀.preimage continuous_swap, hV, hθn, ht₀V,
    hT₀_cd.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ h ↦ h, hT₀_self,
    fun p hp ↦ let ⟨⟨ht_mem, hΩ_mem⟩, hV_mem, hEq⟩ := hT₀_mem (p.2, p.1) hp
      ⟨ht_mem, hΩ_mem, hV_mem, hEq⟩⟩

/-- Equivalence of the $T$-model PDE in $(n, \theta)$ coordinates with the $N$-model PDE. -/
theorem pde_T_n_theta_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {N T_tilde : ℝ → ℝ → ℝ} {U Ω : Set (ℝ × ℝ)} {T_end n θ : ℝ}
    (hT_end : 0 ≤ T_end) (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hN : ContDiffOn ℝ 1 (Function.uncurry N) Ω)
    (hT : ContDiffOn ℝ 1 (Function.uncurry T_tilde) U)
    (hv : ContinuousOn v (Icc 0 T_end)) (hnθ : (n, θ) ∈ U)
    (hT_mem : T_tilde n θ ∈ Ioo 0 T_end)
    (hpΩ : (T_tilde n θ, θ - networkTravelDist v (T_tilde n θ)) ∈ Ω)
    (hinv : ∀ p ∈ U, N (T_tilde p.1 p.2) (p.2 - networkTravelDist v (T_tilde p.1 p.2)) = p.1) :
    (enteringRate f φ (T_tilde n θ) (θ - networkTravelDist v (T_tilde n θ)) *
        partialFst (Function.uncurry T_tilde) (n, θ) = 1) ↔
      (partialFst (Function.uncurry N) (T_tilde n θ, θ - networkTravelDist v (T_tilde n θ)) -
        v (T_tilde n θ) *
          partialSnd (Function.uncurry N) (T_tilde n θ, θ - networkTravelDist v (T_tilde n θ)) =
        enteringRate f φ (T_tilde n θ) (θ - networkTravelDist v (T_tilde n θ))) := by
  let t : ℝ := T_tilde n θ
  let x : ℝ := θ - networkTravelDist v t
  have hTn : HasDerivAt (fun m ↦ T_tilde m θ) (partialFst (Function.uncurry T_tilde) (n, θ)) n :=
    (hT.differentiableAt_fst hU le_rfl hnθ).hasDerivAt
  have hz_d := hasDerivAt_networkTravelDist hT_end hv hT_mem
  have hxn : HasDerivAt (fun m ↦ θ - networkTravelDist v (T_tilde m θ))
      (-(v t * partialFst (Function.uncurry T_tilde) (n, θ))) n :=
    ((hz_d.comp n hTn).const_sub θ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hev : (fun m ↦ Function.uncurry N (T_tilde m θ, θ - networkTravelDist v (T_tilde m θ)))
      =ᶠ[𝓝 n] id := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hnθ)] with m hm using hinv (m, θ) hm
  have h_eq := ((hasDerivAt_comp_curve hΩ hN hpΩ hTn hxn).congr_of_eventuallyEq hev.symm).unique
    (hasDerivAt_id n)
  simp only [smul_eq_mul] at h_eq
  have hchain : (partialFst (Function.uncurry N) (t, x) -
      v t * partialSnd (Function.uncurry N) (t, x)) *
      partialFst (Function.uncurry T_tilde) (n, θ) = 1 := by linear_combination h_eq
  have hTn_ne := right_ne_zero_of_mul_eq_one hchain
  constructor <;> intro h
  · have hmul : (partialFst (Function.uncurry N) (t, x) -
        v t * partialSnd (Function.uncurry N) (t, x) - enteringRate f φ t x) *
        partialFst (Function.uncurry T_tilde) (n, θ) = 0 := by linear_combination hchain - h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hTn_ne)
  · linear_combination hchain - h * partialFst (Function.uncurry T_tilde) (n, θ)

/-- Network travel distance $\tilde Z(n, \theta) = z(\tilde T(n, \theta))$ in $(n, \theta)$
coordinates. -/
def travelDistOfOrderNTheta (v : ℝ → ℝ) (T_tilde : ℝ → ℝ → ℝ) (n θ : ℝ) : ℝ :=
  networkTravelDist v (T_tilde n θ)

theorem travelDistOfOrderNTheta_def (v : ℝ → ℝ) (T_tilde : ℝ → ℝ → ℝ) :
    travelDistOfOrderNTheta v T_tilde = fun n θ ↦ networkTravelDist v (T_tilde n θ) := by rfl

@[simp] theorem travelDistOfOrderNTheta_apply (v : ℝ → ℝ) (T_tilde : ℝ → ℝ → ℝ) (n θ : ℝ) :
    travelDistOfOrderNTheta v T_tilde n θ = networkTravelDist v (T_tilde n θ) := by rfl

/-- Equivalence of the $Z$-model PDE in $(n, \theta)$ coordinates with the $(n, \theta)$
$T$-model PDE. -/
theorem pde_Z_n_theta_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T_tilde : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {T_end n θ : ℝ}
    (hT_end : 0 ≤ T_end) (hU : IsOpen U) (hnθ : (n, θ) ∈ U)
    (hv : ContinuousOn v (Icc 0 T_end)) (hv_pos : ∀ s ∈ Ioo 0 T_end, 0 < v s)
    (hT_mem : T_tilde n θ ∈ Ioo 0 T_end) (hT : ContDiffOn ℝ 1 (Function.uncurry T_tilde) U) :
    ((enteringRate f φ (travelTime v T_end (travelDistOfOrderNTheta v T_tilde n θ))
        (θ - travelDistOfOrderNTheta v T_tilde n θ) /
        v (travelTime v T_end (travelDistOfOrderNTheta v T_tilde n θ))) *
        partialFst (Function.uncurry (travelDistOfOrderNTheta v T_tilde)) (n, θ) = 1) ↔
      (enteringRate f φ (T_tilde n θ) (θ - networkTravelDist v (T_tilde n θ)) *
        partialFst (Function.uncurry T_tilde) (n, θ) = 1) := by
  have hZn : partialFst (Function.uncurry (travelDistOfOrderNTheta v T_tilde)) (n, θ) =
      v (T_tilde n θ) * partialFst (Function.uncurry T_tilde) (n, θ) := by
    rw [partialFst_def]
    exact ((hasDerivAt_networkTravelDist hT_end hv hT_mem).comp n
      (hT.differentiableAt_fst hU le_rfl hnθ).hasDerivAt).deriv
  have hτ := travelTime_networkTravelDist_eq hT_end hv hv_pos (Ioo_subset_Icc_self hT_mem)
  have hv_ne : v (T_tilde n θ) ≠ 0 := (hv_pos _ hT_mem).ne'
  have hcancel : enteringRate f φ (T_tilde n θ) (θ - networkTravelDist v (T_tilde n θ)) /
      v (T_tilde n θ) * (v (T_tilde n θ) * partialFst (Function.uncurry T_tilde) (n, θ)) =
      enteringRate f φ (T_tilde n θ) (θ - networkTravelDist v (T_tilde n θ)) *
        partialFst (Function.uncurry T_tilde) (n, θ) := by
    field_simp [hv_ne]
  rw [hZn, travelDistOfOrderNTheta_apply, hτ, hcancel]

/-- Remaining distance $\tilde X(\theta, n) = \theta - z(\tilde T(n, \theta))$ in $(\theta, n)$
coordinates. -/
def remDistOfOrderThetaN (v : ℝ → ℝ) (T_tilde : ℝ → ℝ → ℝ) (θ n : ℝ) : ℝ :=
  θ - networkTravelDist v (T_tilde n θ)

theorem remDistOfOrderThetaN_def (v : ℝ → ℝ) (T_tilde : ℝ → ℝ → ℝ) :
    remDistOfOrderThetaN v T_tilde = fun θ n ↦ θ - networkTravelDist v (T_tilde n θ) := by rfl

@[simp] theorem remDistOfOrderThetaN_apply (v : ℝ → ℝ) (T_tilde : ℝ → ℝ → ℝ) (θ n : ℝ) :
    remDistOfOrderThetaN v T_tilde θ n = θ - networkTravelDist v (T_tilde n θ) := by rfl

/-- Equivalence of the $X$-model PDE in $(\theta, n)$ coordinates with the $(n, \theta)$
$T$-model PDE. -/
theorem pde_X_theta_n_model {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T_tilde : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {T_end θ n : ℝ}
    (hT_end : 0 ≤ T_end) (hU : IsOpen U) (hnθ : (n, θ) ∈ U)
    (hv : ContinuousOn v (Icc 0 T_end)) (hv_pos : ∀ s ∈ Ioo 0 T_end, 0 < v s)
    (hT_mem : T_tilde n θ ∈ Ioo 0 T_end) (hT : ContDiffOn ℝ 1 (Function.uncurry T_tilde) U) :
    (enteringRate f φ (travelTime v T_end (θ - remDistOfOrderThetaN v T_tilde θ n))
          (remDistOfOrderThetaN v T_tilde θ n) ≠ 0 ∧
        partialSnd (Function.uncurry (remDistOfOrderThetaN v T_tilde)) (θ, n) =
          -v (travelTime v T_end (θ - remDistOfOrderThetaN v T_tilde θ n)) /
            enteringRate f φ (travelTime v T_end (θ - remDistOfOrderThetaN v T_tilde θ n))
              (remDistOfOrderThetaN v T_tilde θ n)) ↔
      (enteringRate f φ (T_tilde n θ) (θ - networkTravelDist v (T_tilde n θ)) *
        partialFst (Function.uncurry T_tilde) (n, θ) = 1) := by
  have hXn : partialSnd (Function.uncurry (remDistOfOrderThetaN v T_tilde)) (θ, n) =
      -(v (T_tilde n θ) * partialFst (Function.uncurry T_tilde) (n, θ)) := by
    rw [partialSnd_def]
    exact (((hasDerivAt_networkTravelDist hT_end hv hT_mem).comp n
      (hT.differentiableAt_fst hU le_rfl hnθ).hasDerivAt).const_sub θ).deriv
  have hτ_eq : travelTime v T_end (θ - remDistOfOrderThetaN v T_tilde θ n) = T_tilde n θ := by
    rw [remDistOfOrderThetaN_apply, sub_sub_cancel]
    exact travelTime_networkTravelDist_eq hT_end hv hv_pos (Ioo_subset_Icc_self hT_mem)
  have hv_ne : v (T_tilde n θ) ≠ 0 := (hv_pos _ hT_mem).ne'
  rw [hXn, hτ_eq, remDistOfOrderThetaN_apply]
  constructor
  · rintro ⟨hf_ne, h⟩
    have hmul := (eq_div_iff hf_ne).mp h
    have hv_eq : v (T_tilde n θ) *
        (enteringRate f φ (T_tilde n θ) (θ - networkTravelDist v (T_tilde n θ)) *
          partialFst (Function.uncurry T_tilde) (n, θ) - 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hv_eq).resolve_left hv_ne)
  · intro h
    have hf_ne := left_ne_zero_of_mul_eq_one h
    exact ⟨hf_ne, (eq_div_iff hf_ne).mpr (by linear_combination -v (T_tilde n θ) * h)⟩

end Papers.arxiv_2505_10014

end
