module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06053.CoordinateProgress

/-!
# Zero-Respecting Compressed Algorithms and Unidirectional Safe-EF

Formalization of Appendix E.1–E.2 (`traceProgBound`, coordinate-discovery progression bounds for
broadcast-coupled zero-respecting protocols, and unidirectional `Safe-EF`) of `arXiv:2505.06053v1`,
building on `CompressedProtocolTrace`, `IsLiteralZeroRespecting`, and `IsBroadcastZeroRespecting`
(`Defs.lean`) and `coordSupportProg` (`CoordinateProgress.lean`), all inside
`namespace Papers.arxiv_2505_06053` under standard Lean axioms:

1. **Trace progression envelope (`TraceProgBound`)**: `traceProgBound`,
   `one_le_traceProgBound`, `traceProgBound_le_dim_add_one`, `traceProgBound_mono`, and
   `coordSupportProg_compMsg_add_one_le_traceProgBound`.
2. **Broadcast zero-respecting progression (`BroadcastProg`)**:
   `IsBroadcastZeroRespecting.coordSupportProg_output_le`, `IsBroadcastZeroRespecting.prog_bound`,
   `IsBroadcastZeroRespecting.traceProgBound_succ_le_add_ite`, and
   `IsBroadcastZeroRespecting.traceProgBound_le_one_add_sum_ite`.
3. **Unidirectional `Safe-EF` zero-respecting property (`SafeEFZeroRespecting`)**:
   `safeEFRoundIter`, `safeEFTrace` ($C_0 = \mathrm{id}$, $x^0 = 0$),
   `safeEFTrace_isBroadcastZeroRespecting`, and `safeEFIter_isLiteralZeroRespecting`.

## Formalization Notes
See `README.md#formalization-notes` for `IsLiteralZeroRespecting` vs.
`IsBroadcastZeroRespecting`.
-/

public section

open Finset BigOperators
open scoped InnerProductSpace

namespace Papers.arxiv_2505_06053

/-! ### 1. Progression envelope `traceProgBound` and broadcast zero-respecting bounds -/

section TraceProgBound

variable {n d T : ℕ} (tr : CompressedProtocolTrace n d T)

/-- Progression envelope $B^{(t)}$: $B^{(0)} = 1$ and
$B^{(t+1)} = \max(B^{(t)}, 1 + \max_i \mathrm{prog}(\mathcal{V}_{w_i \to s}^{t,\star}))$. -/
noncomputable def traceProgBound : ℕ → ℕ
  | 0 => 1
  | t + 1 => max (traceProgBound t) (1 + Finset.univ.sup fun i : Fin n ↦
      coordSupportProgSet (tr.compMsgs i t : Set (EuclideanSpace ℝ (Fin d))))

@[simp, grind =] theorem traceProgBound_zero : traceProgBound tr 0 = 1 := by
  unfold traceProgBound; rfl

@[simp, grind =] theorem traceProgBound_succ (t : ℕ) :
    traceProgBound tr (t + 1) = max (traceProgBound tr t) (1 + Finset.univ.sup fun i : Fin n ↦
      coordSupportProgSet (tr.compMsgs i t : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [traceProgBound]

/-- `1 ≤ traceProgBound tr t` for all `t`. -/
theorem one_le_traceProgBound (t : ℕ) : 1 ≤ traceProgBound tr t := by
  induction t with | zero => simp | succ _ ih => exact ih.trans (le_max_left _ _)

/-- `traceProgBound tr t` is bounded above by `d + 1`. -/
theorem traceProgBound_le_dim_add_one (t : ℕ) : traceProgBound tr t ≤ d + 1 := by
  induction t with | zero => simp | succ t ih =>
    have := Finset.sup_le (s := Finset.univ) (f := fun i : Fin n ↦
      coordSupportProgSet (tr.compMsgs i t : Set (EuclideanSpace ℝ (Fin d))))
      fun _ _ ↦ coordSupportProgSet_le_dim _
    exact max_le ih (by omega)

/-- Monotonicity of `traceProgBound tr` in `t`. -/
theorem traceProgBound_mono {s t : ℕ} (hst : s ≤ t) :
    traceProgBound tr s ≤ traceProgBound tr t := by
  induction hst with | refl => exact le_rfl | @step _ _ ih => exact ih.trans (le_max_left _ _)

end TraceProgBound

/-- Any compressed message in round `r < t` satisfies
`coordSupportProg w + 1 ≤ traceProgBound tr t`. -/
theorem coordSupportProg_compMsg_add_one_le_traceProgBound {n d T : ℕ}
    {tr : CompressedProtocolTrace n d T} {i : Fin n} {r t : ℕ} (hrt : r < t)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ tr.compMsgs i r) :
    coordSupportProg w + 1 ≤ traceProgBound tr t := by
  have h1 := le_coordSupportProgSet (Finset.mem_coe.mpr hw)
  have h2 := Finset.le_sup (f := fun k : Fin n ↦
    coordSupportProgSet (tr.compMsgs k r : Set (EuclideanSpace ℝ (Fin d)))) (Finset.mem_univ i)
  have h3 := (le_max_right (traceProgBound tr r) _).trans
    (traceProgBound_mono tr (Nat.add_one_le_iff.mpr hrt))
  omega

section BroadcastProg

variable {n d T : ℕ} {f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {tr : CompressedProtocolTrace n d T} (h : IsBroadcastZeroRespecting f' g' tr)

include h

/-- Server broadcasts in round `r < t` satisfy `coordSupportProg v + 1 ≤ traceProgBound tr t`. -/
theorem IsBroadcastZeroRespecting.coordSupportProg_bcast_add_one_le
    {r t : ℕ} (hrT : r < T) (hrt : r < t) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ tr.bcasts r) :
    coordSupportProg v + 1 ≤ traceProgBound tr t := by
  have h1 := one_le_traceProgBound tr t
  suffices coordSupportProg v ≤ traceProgBound tr t - 1 by omega
  refine coordSupportProg_le_iff.mpr fun j hj ↦ ?_
  rcases h.bcast_support r hrT v hv j hj with ⟨s, hs, _, _, hw, hwj⟩
  have := coordSupportProg_compMsg_add_one_le_traceProgBound (lt_of_le_of_lt hs hrt) hw
  have := lt_coordSupportProg_of_ne_zero hwj; omega

/-- Query points `tr.y i s` (`s < T`, `s ≤ t`) satisfy
`coordSupportProg (tr.y i s) + 1 ≤ traceProgBound tr t`. -/
theorem IsBroadcastZeroRespecting.coordSupportProg_y_add_one_le
    {s t : ℕ} (hsT : s < T) (hst : s ≤ t) (i : Fin n) :
    coordSupportProg (tr.y i s) + 1 ≤ traceProgBound tr t := by
  have h1 := one_le_traceProgBound tr t
  suffices coordSupportProg (tr.y i s) ≤ traceProgBound tr t - 1 by omega
  refine coordSupportProg_le_iff.mpr fun j hj ↦ ?_
  rcases h.query_support s hsT i j hj with ⟨r, hrs, _, hv, hvj⟩ | ⟨r, hrs, _, hw, hwj⟩
  · have := h.coordSupportProg_bcast_add_one_le (hrs.trans hsT) (lt_of_lt_of_le hrs hst) hv
    have := lt_coordSupportProg_of_ne_zero hvj; omega
  · have := coordSupportProg_compMsg_add_one_le_traceProgBound (lt_of_lt_of_le hrs hst) hw
    have := lt_coordSupportProg_of_ne_zero hwj; omega

section UnitStepOracles

variable (hf' : ∀ i x, coordSupportProg (f' i x) ≤ coordSupportProg x + 1)
  (hg' : ∀ i x, coordSupportProg (g' i x) ≤ coordSupportProg x + 1)

include hf' hg'

/-- Pre-compression messages `v ∈ tr.preMsgs i t` (`t < T`) satisfy
`coordSupportProg v ≤ traceProgBound tr t`. -/
theorem IsBroadcastZeroRespecting.coordSupportProg_preMsg_le
    {t : ℕ} (ht : t < T) (i : Fin n) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ tr.preMsgs i t) :
    coordSupportProg v ≤ traceProgBound tr t := by
  refine coordSupportProg_le_iff.mpr fun j hj ↦ ?_
  rcases h.preMsg_support t ht i v hv j hj with
    ⟨r, hrt, _, hw, hwj⟩ | ⟨r, hrt, _, hw, hwj⟩ | ⟨s, hst, hsj⟩
  · have := h.coordSupportProg_bcast_add_one_le (hrt.trans ht) hrt hw
    have := lt_coordSupportProg_of_ne_zero hwj; omega
  · have := coordSupportProg_compMsg_add_one_le_traceProgBound hrt hw
    have := lt_coordSupportProg_of_ne_zero hwj; omega
  · have hy := h.coordSupportProg_y_add_one_le (lt_of_le_of_lt hst ht) hst i
    exact hsj.elim
      (fun hfj ↦ (add_one_le_coordSupportProg_of_ne_zero hfj).trans ((hf' i _).trans hy))
      (fun hgj ↦ (add_one_le_coordSupportProg_of_ne_zero hgj).trans ((hg' i _).trans hy))

/-- Local models `tr.x i s` (`s ≤ T`) satisfy `coordSupportProg (tr.x i s) ≤ traceProgBound tr s`.
-/
theorem IsBroadcastZeroRespecting.coordSupportProg_x_le
    {s : ℕ} (hs : s ≤ T) (i : Fin n) : coordSupportProg (tr.x i s) ≤ traceProgBound tr s := by
  cases s with
  | zero => rw [h.init_zero i, coordSupportProg_zero]; exact Nat.zero_le _
  | succ t =>
    refine coordSupportProg_le_iff.mpr fun j hj ↦ ?_
    rcases h.model_support t hs i j hj with
      ⟨r, hrt, _, hv, hvj⟩ | ⟨r, hrt, _, hw, hwj⟩ | ⟨r, hrt, hrj⟩
    · have := h.coordSupportProg_bcast_add_one_le
        (lt_of_le_of_lt hrt hs) (Nat.lt_add_one_iff.mpr hrt) hv
      have := lt_coordSupportProg_of_ne_zero hvj; omega
    · have := coordSupportProg_compMsg_add_one_le_traceProgBound (Nat.lt_add_one_iff.mpr hrt) hw
      have := lt_coordSupportProg_of_ne_zero hwj; omega
    · have hy := h.coordSupportProg_y_add_one_le
        (lt_of_le_of_lt hrt hs) (hrt.trans (Nat.le_succ t)) i
      exact hrj.elim
        (fun hfj ↦ (add_one_le_coordSupportProg_of_ne_zero hfj).trans ((hf' i _).trans hy))
        (fun hgj ↦ (add_one_le_coordSupportProg_of_ne_zero hgj).trans ((hg' i _).trans hy))

/-- Under `IsBroadcastZeroRespecting` and unit-step subgradient progression,
`coordSupportProg tr.output ≤ traceProgBound tr T`. -/
theorem IsBroadcastZeroRespecting.coordSupportProg_output_le :
    coordSupportProg tr.output ≤ traceProgBound tr T := by
  refine (coordSupportProg_span_le tr.output_mem_span).trans (coordSupportProgSet_le_iff.mpr ?_)
  rintro _ ⟨i, s, hs, rfl⟩
  exact (h.coordSupportProg_x_le hf' hg' hs i).trans (traceProgBound_mono tr hs)

/-- If `traceProgBound tr T ≤ k`, then `tr.output j = 0` for all `k ≤ j.1`. -/
theorem IsBroadcastZeroRespecting.output_eq_zero_of_traceProgBound_le
    {k : ℕ} (hk : traceProgBound tr T ≤ k) {j : Fin d} (hj : k ≤ j.1) : tr.output j = 0 :=
  eq_zero_of_coordSupportProg_le ((h.coordSupportProg_output_le hf' hg').trans hk) hj

/-- Bundled progression bound for `IsBroadcastZeroRespecting`. -/
theorem IsBroadcastZeroRespecting.prog_bound :
    (∀ t < T, ∀ i : Fin n, ∀ v ∈ tr.preMsgs i t, coordSupportProg v ≤ traceProgBound tr t) ∧
      coordSupportProg tr.output ≤ traceProgBound tr T :=
  ⟨fun _ ht i _ hv ↦ h.coordSupportProg_preMsg_le hf' hg' ht i hv,
   h.coordSupportProg_output_le hf' hg'⟩

/-- Support-nonincreasing round-`t` compressors yield `traceProgBound tr (t+1) ≤ B(t) + 1`. -/
theorem IsBroadcastZeroRespecting.traceProgBound_succ_le_of_coordSupportProg_le {t : ℕ}
    (ht : t < T) (hC : ∀ i : Fin n, ∀ v ∈ tr.preMsgs i t,
      coordSupportProg (tr.compressors t i v) ≤ coordSupportProg v) :
    traceProgBound tr (t + 1) ≤ traceProgBound tr t + 1 := by
  rw [traceProgBound_succ]
  have hsup : (Finset.univ.sup fun i : Fin n ↦
      coordSupportProgSet (tr.compMsgs i t : Set (EuclideanSpace ℝ (Fin d)))) ≤
      traceProgBound tr t := by
    refine Finset.sup_le fun i _ ↦ coordSupportProgSet_le_iff.mpr fun w hw ↦ ?_
    rcases (tr.compMsgs_mem_iff i t w).mp (Finset.mem_coe.mp hw) with ⟨v, hv, rfl⟩
    exact (hC i v hv).trans (h.coordSupportProg_preMsg_le hf' hg' ht i hv)
  exact max_le (Nat.le_succ _) (by omega)

/-- Under support-nonincreasing compressors, `traceProgBound tr t ≤ t + 1` for all `t ≤ T`. -/
theorem IsBroadcastZeroRespecting.traceProgBound_le_add_one
    (hC : ∀ t < T, ∀ i : Fin n, ∀ v ∈ tr.preMsgs i t,
      coordSupportProg (tr.compressors t i v) ≤ coordSupportProg v) :
    ∀ t ≤ T, traceProgBound tr t ≤ t + 1 := by
  intro t ht; induction t with | zero => simp | succ t ih =>
    have := h.traceProgBound_succ_le_of_coordSupportProg_le hf' hg' ht (hC t ht)
    have := ih (Nat.le_of_succ_le ht); omega

/-- If round `t < T` uses `coordMaskCompressor S` and `⟨k, hk⟩ ∉ S` for `B(t) = k + 1`, then
`traceProgBound tr (t + 1) = traceProgBound tr t`. -/
theorem IsBroadcastZeroRespecting.traceProgBound_succ_eq_of_notMem {t k : ℕ} (ht : t < T)
    {S : Finset (Fin d)} (hC : ∀ i : Fin n, tr.compressors t i = coordMaskCompressor S)
    (hk_eq : traceProgBound tr t = k + 1) (hk : k < d) (hnot : ⟨k, hk⟩ ∉ S) :
    traceProgBound tr (t + 1) = traceProgBound tr t := by
  rw [traceProgBound_succ]
  have hsup : (Finset.univ.sup fun i : Fin n ↦
      coordSupportProgSet (tr.compMsgs i t : Set (EuclideanSpace ℝ (Fin d)))) ≤ k := by
    refine Finset.sup_le fun i _ ↦ coordSupportProgSet_le_iff.mpr fun w hw ↦ ?_
    rcases (tr.compMsgs_mem_iff i t w).mp (Finset.mem_coe.mp hw) with ⟨v, hv, rfl⟩
    rw [hC i]
    exact coordSupportProg_coordMaskCompressor_le_of_notMem
      (hk_eq ▸ h.coordSupportProg_preMsg_le hf' hg' ht i hv) hk hnot
  exact max_eq_left (by omega)

/-- Strict increment `traceProgBound tr t < traceProgBound tr (t + 1)` under mask `S` forces
`traceProgBound tr (t + 1) = traceProgBound tr t + 1` and `⟨traceProgBound tr t - 1, _⟩ ∈ S`. -/
theorem IsBroadcastZeroRespecting.mem_mask_of_traceProgBound_lt_succ {t : ℕ} (ht : t < T)
    {S : Finset (Fin d)} (hC : ∀ i : Fin n, tr.compressors t i = coordMaskCompressor S)
    (hlt : traceProgBound tr t < traceProgBound tr (t + 1)) :
    traceProgBound tr (t + 1) = traceProgBound tr t + 1 ∧
      ∃ hk : traceProgBound tr t - 1 < d, ⟨traceProgBound tr t - 1, hk⟩ ∈ S := by
  have hstep := h.traceProgBound_succ_le_of_coordSupportProg_le hf' hg' ht fun i v _ ↦ by
    rw [hC i]; exact coordSupportProg_coordMaskCompressor_le S v
  have hdim := traceProgBound_le_dim_add_one tr (t + 1)
  have h1 := one_le_traceProgBound tr t
  have hk_lt : traceProgBound tr t - 1 < d := by omega
  refine ⟨by omega, hk_lt, ?_⟩
  by_contra hnot
  have := h.traceProgBound_succ_eq_of_notMem hf' hg' ht hC (Nat.sub_add_cancel h1).symm hk_lt hnot
  omega

/-- One-step `traceProgBound` increment bound as an indicator over frontier inclusion in `S`. -/
theorem IsBroadcastZeroRespecting.traceProgBound_succ_le_add_ite {t : ℕ} (ht : t < T)
    {S : Finset (Fin d)} (hC : ∀ i : Fin n, tr.compressors t i = coordMaskCompressor S) :
    traceProgBound tr (t + 1) ≤ traceProgBound tr t +
      by classical exact
        if ∃ hk : traceProgBound tr t - 1 < d, ⟨traceProgBound tr t - 1, hk⟩ ∈ S
        then 1 else 0 := by
  classical
  by_cases hlt : traceProgBound tr t < traceProgBound tr (t + 1)
  · obtain ⟨heq, hk, hmem⟩ := h.mem_mask_of_traceProgBound_lt_succ hf' hg' ht hC hlt
    rw [heq]; split_ifs with hcond <;> [rfl; exact (hcond ⟨hk, hmem⟩).elim]
  · exact (Nat.le_of_not_lt hlt).trans (Nat.le_add_right _ _)

/-- Telescoping indicator bound for `traceProgBound tr T` under shared mask compression. -/
theorem IsBroadcastZeroRespecting.traceProgBound_le_one_add_sum_ite
    {S : ℕ → Finset (Fin d)}
    (hC : ∀ t < T, ∀ i : Fin n, tr.compressors t i = coordMaskCompressor (S t)) :
    traceProgBound tr T ≤ 1 + ∑ t ∈ Finset.range T,
      by classical exact
        if ∃ hk : traceProgBound tr t - 1 < d, ⟨traceProgBound tr t - 1, hk⟩ ∈ S t
        then 1 else 0 := by
  classical
  have hbound : ∀ k ≤ T, traceProgBound tr k ≤ 1 + ∑ t ∈ Finset.range k,
      by classical exact
        if ∃ hk : traceProgBound tr t - 1 < d, ⟨traceProgBound tr t - 1, hk⟩ ∈ S t
        then 1 else 0 := by
    intro k hk; induction k with | zero => simp | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk' := h.traceProgBound_succ_le_add_ite hf' hg' hk (hC k hk)
      have ih' := ih (Nat.le_of_succ_le hk); omega
  exact hbound T le_rfl

end UnitStepOracles

end BroadcastProg

/-! ### 2. Unidirectional `Safe-EF` is zero-respecting -/

section SafeEFZeroRespecting

section SafeEFRound

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (n : ℕ) (γ c : ℝ)
  (C_round : ℕ → Fin n → E → E) (g : Fin n → E → ℝ) (f' g' : Fin n → E → E) (x0 : E)

/-- Round-varying trajectory of unidirectional `Safe-EF` (`C0 = id`) with `C_round`. -/
noncomputable def safeEFRoundIter : ℕ → SafeEFState n E
  | 0 => safeEFInit n x0
  | t + 1 => safeEFStep n γ c id (C_round t) g f' g' (safeEFRoundIter t)

@[simp, grind =] theorem safeEFRoundIter_zero :
    safeEFRoundIter n γ c C_round g f' g' x0 0 = safeEFInit n x0 := by
  unfold safeEFRoundIter; rfl

@[simp, grind =] theorem safeEFRoundIter_succ (t : ℕ) :
    safeEFRoundIter n γ c C_round g f' g' x0 (t + 1) =
      safeEFStep n γ c id (C_round t) g f' g' (safeEFRoundIter n γ c C_round g f' g' x0 t) := by
  rw [safeEFRoundIter]

private lemma safeEFRoundIter_x_eq_w (t : ℕ) :
    (safeEFRoundIter n γ c C_round g f' g' x0 t).x =
      (safeEFRoundIter n γ c C_round g f' g' x0 t).w := by
  cases t with | zero => simp [safeEFInit_x, safeEFInit_w] | succ _ => simp [safeEFStep_x]

end SafeEFRound

/-- For time-independent `Ci`, `safeEFRoundIter` coincides with `safeEFIter` (`C0 = id`). -/
theorem safeEFRoundIter_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (γ c : ℝ) (Ci : Fin n → E → E) (g : Fin n → E → ℝ) (f' g' : Fin n → E → E)
    (x0 : E) (t : ℕ) :
    safeEFRoundIter n γ c (fun _ ↦ Ci) g f' g' x0 t = safeEFIter n γ c id Ci g f' g' x0 t := by
  induction t with | zero => rfl | succ _ ih => simp [safeEFRoundIter_succ, safeEFIter_succ, ih]

private lemma safeEFRoundIter_zero_workers_w {E : Type*} [AddCommGroup E] [Module ℝ E]
    (γ c : ℝ) (C_round : ℕ → Fin 0 → E → E) (g : Fin 0 → E → ℝ) (f' g' : Fin 0 → E → E) (t : ℕ) :
    (safeEFRoundIter 0 γ c C_round g f' g' 0 t).w = 0 := by
  induction t with | zero => simp [safeEFInit_w] | succ _ ih => simp [safeEFStep_w, ih]

section SafeEFSupportHelpers

variable {n d : ℕ} (γ c : ℝ)
  (C_round : ℕ → Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (g : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
  (f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

private lemma safeEFRoundIter_e_ne_zero {t : ℕ} {i : Fin n} {j : Fin d}
    (hj : (safeEFRoundIter n γ c C_round g f' g' 0 t).e i j ≠ 0) :
    (∃ s < t, f' i (safeEFRoundIter n γ c C_round g f' g' 0 s).x j ≠ 0 ∨
      g' i (safeEFRoundIter n γ c C_round g f' g' 0 s).x j ≠ 0) ∨
    (∃ r < t, C_round r i ((safeEFRoundIter n γ c C_round g f' g' 0 r).e i +
      safeEFDir n c g f' g' (safeEFRoundIter n γ c C_round g f' g' 0 r).x i) j ≠ 0) := by
  induction t with | zero => simp at hj | succ t ih =>
    rw [safeEFRoundIter_succ, safeEFStep_e] at hj
    set st := safeEFRoundIter n γ c C_round g f' g' 0 t
    by_cases he : st.e i j = 0
    · by_cases hh : safeEFDir n c g f' g' st.x i j = 0
      · exact Or.inr ⟨t, Nat.lt_succ_self t, fun h0 ↦ hj (by
          rw [PiLp.sub_apply, PiLp.add_apply, he, hh]
          have h0' : C_round t i (st.e i + safeEFDir n c g f' g' st.x i) j = 0 := h0; simp [h0'])⟩
      · refine Or.inl ⟨t, Nat.lt_succ_self t, ?_⟩
        rw [safeEFDir_def] at hh; split_ifs at hh <;> [exact Or.inl hh; exact Or.inr hh]
    · exact (ih he).elim (fun ⟨s, hst, hs⟩ ↦ Or.inl ⟨s, hst.trans (Nat.lt_succ_self t), hs⟩)
        (fun ⟨r, hrt, hr⟩ ↦ Or.inr ⟨r, hrt.trans (Nat.lt_succ_self t), hr⟩)

private lemma safeEFRoundIter_w_ne_zero {t : ℕ} {j : Fin d}
    (hj : (safeEFRoundIter n γ c C_round g f' g' 0 t).w j ≠ 0) :
    ∃ s < t, ∃ i : Fin n, C_round s i ((safeEFRoundIter n γ c C_round g f' g' 0 s).e i +
      safeEFDir n c g f' g' (safeEFRoundIter n γ c C_round g f' g' 0 s).x i) j ≠ 0 := by
  induction t with | zero => simp at hj | succ t ih =>
    rw [safeEFRoundIter_succ, safeEFStep_w] at hj
    set st := safeEFRoundIter n γ c C_round g f' g' 0 t
    by_cases hw : st.w j = 0
    · have hsum : (∑ i : Fin n, C_round t i (st.e i + safeEFDir n c g f' g' st.x i) j) ≠ 0 :=
        fun h0 ↦ hj (by
          rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
            WithLp.ofLp_sum, Finset.sum_apply, hw, h0]; simp)
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      exact ⟨t, Nat.lt_succ_self t, i, hi⟩
    · obtain ⟨s, hst, i, hi⟩ := ih hw; exact ⟨s, hst.trans (Nat.lt_succ_self t), i, hi⟩

end SafeEFSupportHelpers

/-- Unidirectional `Safe-EF` trace (`C0 = id`, `x0 = 0`) with compressors `C_round`. -/
noncomputable def safeEFTrace {n d : ℕ} (T : ℕ) (γ c : ℝ)
    (C_round : ℕ → Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    CompressedProtocolTrace n d T :=
  let iter := safeEFRoundIter n γ c C_round g f' g' 0
  { y := fun _ t ↦ (iter t).x
    z := fun _ t ↦ (iter t).x
    x := fun _ t ↦ (iter t).x
    preMsgs := fun i t ↦ {(iter t).e i + safeEFDir n c g f' g' (iter t).x i}
    compMsgs := fun i t ↦ {C_round t i ((iter t).e i + safeEFDir n c g f' g' (iter t).x i)}
    compressors := C_round
    compMsgs_mem_iff := fun _ _ _ ↦ by simp only [Finset.mem_singleton, exists_eq_left, eq_comm]
    bcasts := fun t ↦ {(iter (t + 1)).x}
    output := safeEFAvgIter n c g (fun s ↦ (iter s).x) T
    output_mem_span := by
      rw [safeEFAvgIter_def]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s hs ↦ ?_)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [safeEFRoundIter_x_eq_w, safeEFRoundIter_zero_workers_w]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨0, hn⟩, s, (mem_safeEFFeasibleSteps_iff.mp hs).1.le, rfl⟩ }

section SafeEFTraceLemmas

variable {n d T : ℕ} (γ c : ℝ)
  (C_round : ℕ → Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (Ci : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (g : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
  (f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

@[simp, grind =] theorem safeEFTrace_x (i : Fin n) (t : ℕ) :
    (safeEFTrace T γ c C_round g f' g').x i t =
      (safeEFRoundIter n γ c C_round g f' g' 0 t).x := by
  unfold safeEFTrace; rfl

@[simp, grind =] theorem safeEFTrace_y (i : Fin n) (t : ℕ) :
    (safeEFTrace T γ c C_round g f' g').y i t =
      (safeEFRoundIter n γ c C_round g f' g' 0 t).x := by
  unfold safeEFTrace; rfl

@[simp, grind =] theorem safeEFTrace_z (i : Fin n) (t : ℕ) :
    (safeEFTrace T γ c C_round g f' g').z i t =
      (safeEFRoundIter n γ c C_round g f' g' 0 t).x := by
  unfold safeEFTrace; rfl

@[simp, grind =] theorem safeEFTrace_preMsgs (i : Fin n) (t : ℕ) :
    (safeEFTrace T γ c C_round g f' g').preMsgs i t =
      {(safeEFRoundIter n γ c C_round g f' g' 0 t).e i +
        safeEFDir n c g f' g' (safeEFRoundIter n γ c C_round g f' g' 0 t).x i} := by
  unfold safeEFTrace; rfl

@[simp, grind =] theorem safeEFTrace_compMsgs (i : Fin n) (t : ℕ) :
    (safeEFTrace T γ c C_round g f' g').compMsgs i t =
      {C_round t i ((safeEFRoundIter n γ c C_round g f' g' 0 t).e i +
        safeEFDir n c g f' g' (safeEFRoundIter n γ c C_round g f' g' 0 t).x i)} := by
  unfold safeEFTrace; rfl

@[simp, grind =] theorem safeEFTrace_compressors (t : ℕ) (i : Fin n) :
    (safeEFTrace T γ c C_round g f' g').compressors t i = C_round t i := by
  unfold safeEFTrace; rfl

@[simp, grind =] theorem safeEFTrace_bcasts (t : ℕ) :
    (safeEFTrace T γ c C_round g f' g').bcasts t =
      {(safeEFRoundIter n γ c C_round g f' g' 0 (t + 1)).x} := by
  unfold safeEFTrace; rfl

@[simp, grind =] theorem safeEFTrace_output :
    (safeEFTrace T γ c C_round g f' g').output =
      safeEFAvgIter n c g (fun s ↦ (safeEFRoundIter n γ c C_round g f' g' 0 s).x) T := by
  unfold safeEFTrace; rfl

/-- For time-independent `Ci`, `safeEFTrace` recovers `safeEFIter` and `safeEFAvgIter`. -/
theorem safeEFTrace_const_eq_safeEFIter :
    (∀ (i : Fin n) (t : ℕ),
      (safeEFTrace T γ c (fun _ ↦ Ci) g f' g').x i t = (safeEFIter n γ c id Ci g f' g' 0 t).x) ∧
    (safeEFTrace T γ c (fun _ ↦ Ci) g f' g').output =
      safeEFAvgIter n c g (fun s ↦ (safeEFIter n γ c id Ci g f' g' 0 s).x) T := by
  simp [safeEFRoundIter_const]

/-- Unidirectional `Safe-EF` (`C0 = id`, `x0 = 0`) satisfies `IsBroadcastZeroRespecting`. -/
theorem safeEFTrace_isBroadcastZeroRespecting :
    IsBroadcastZeroRespecting f' g' (safeEFTrace T γ c C_round g f' g') := by
  refine ⟨fun _ ↦ by simp, ?_, ?_, ?_, ?_⟩
  · intro t _ _ _ hj; cases t with
    | zero => simp at hj
    | succ r =>
      exact Or.inl ⟨r, Nat.lt_succ_self r, _,
        by rw [safeEFTrace_bcasts]; exact mem_singleton_self _, hj⟩
  · exact fun t _ _ _ hj ↦
      Or.inl ⟨t, le_rfl, _, by rw [safeEFTrace_bcasts]; exact mem_singleton_self _, hj⟩
  · intro t _ i v hv j hj
    rw [safeEFTrace_preMsgs] at hv
    obtain rfl := Finset.mem_singleton.mp hv
    by_cases he : (safeEFRoundIter n γ c C_round g f' g' 0 t).e i j = 0
    · have hh : safeEFDir n c g f' g' (safeEFRoundIter n γ c C_round g f' g' 0 t).x i j ≠ 0 :=
        fun h0 ↦ hj (by simp [PiLp.add_apply, he, h0])
      refine Or.inr (Or.inr ⟨t, le_rfl, ?_⟩)
      rw [safeEFDir_def] at hh; split_ifs at hh <;> [exact Or.inl hh; exact Or.inr hh]
    · exact (safeEFRoundIter_e_ne_zero γ c C_round g f' g' he).elim
        (fun ⟨s, hst, hs⟩ ↦ Or.inr (Or.inr ⟨s, hst.le, hs⟩))
        (fun ⟨r, hrt, hr⟩ ↦
          Or.inr (Or.inl ⟨r, hrt, _, by rw [safeEFTrace_compMsgs]; exact mem_singleton_self _,
            hr⟩))
  · intro t _ v hv j hj
    rw [safeEFTrace_bcasts] at hv
    rw [Finset.mem_singleton.mp hv, safeEFRoundIter_x_eq_w] at hj
    obtain ⟨s, hst, i, hi⟩ := safeEFRoundIter_w_ne_zero γ c C_round g f' g' hj
    exact ⟨s, Nat.lt_succ_iff.mp hst, i, _,
      by rw [safeEFTrace_compMsgs]; exact mem_singleton_self _, hi⟩

/-- Unidirectional `Safe-EF` (`C0 = id`, `x0 = 0`) satisfies `IsLiteralZeroRespecting`. -/
theorem safeEFTrace_isLiteralZeroRespecting :
    IsLiteralZeroRespecting f' g' (safeEFTrace T γ c C_round g f' g') :=
  (safeEFTrace_isBroadcastZeroRespecting γ c C_round g f' g').isLiteralZeroRespecting

/-- Time-independent `safeEFIter` (`C0 = id`, `x0 = 0`) satisfies `IsBroadcastZeroRespecting`. -/
theorem safeEFIter_isBroadcastZeroRespecting :
    IsBroadcastZeroRespecting f' g' (safeEFTrace T γ c (fun _ ↦ Ci) g f' g') :=
  safeEFTrace_isBroadcastZeroRespecting γ c (fun _ ↦ Ci) g f' g'

/-- Time-independent `safeEFIter` (`C0 = id`, `x0 = 0`) satisfies `IsLiteralZeroRespecting`. -/
theorem safeEFIter_isLiteralZeroRespecting :
    IsLiteralZeroRespecting f' g' (safeEFTrace T γ c (fun _ ↦ Ci) g f' g') :=
  safeEFTrace_isLiteralZeroRespecting γ c (fun _ ↦ Ci) g f' g'

end SafeEFTraceLemmas

end SafeEFZeroRespecting

end Papers.arxiv_2505_06053
