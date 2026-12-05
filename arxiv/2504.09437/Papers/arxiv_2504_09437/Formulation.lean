module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Amiriara, Mahtab Mirmohseni, Rahim
   Tafazolli, "PLS-Assisted Offloading for Edge Computing-Enabled Post-Quantum Security in
   Resource-Constrained Devices", arXiv:2504.09437, https://arxiv.org/abs/2504.09437. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09437.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Problem Reformulations and Worst-Case Secrecy Bounds (`arXiv:2504.09437`, Section II-B)

This module proves the mathematical equivalences and robustness bounds from Section II-B of
Hamid Amiriara, Mahtab Mirmohseni, and Rahim Tafazolli, *PLS-Assisted Offloading for Edge
Computing-Enabled Post-Quantum Security in Resource-Constrained Devices* (`arXiv:2504.09437`,
`main.tex:196-241`):

## Main results

* `Papers.arxiv_2504_09437.optValPOver_eq_optValP1Over`, `isGlobalMinP1Over_iff`: Exact
  equivalence between the original joint optimization problem `(P)` and its epigraph reformulation
  `(P.1)` (`main.tex:207-215`).
* `Papers.arxiv_2504_09437.eveRateAt_le_eveRateUB`,
  `worstCaseEveRateOver_le_eveRateUB`, `worstCaseEveRate_eq_eveRateUB`: The conservative bound
  `R_k^{\mathrm{EVE},\mathrm{UB}}` (`eq:UR_EVE`, `main.tex:229`) upper-bounds EVE's achievable
  wiretap rate over every admissible CSI uncertainty subset `U \subseteq [-\epsilon, \epsilon]^K`
  (including single-coordinate perturbations `singleCoordBox`), and attains equality over the full
  uncertainty box `[-\epsilon, \epsilon]^K`.
* `Papers.arxiv_2504_09437.secrecyRateLB_le_secrecyRateOver`,
  `totalLatencyOver_le_totalLatencyUB`: Monotonicity of the conservative secrecy-rate lower bound
  `SR_k^{\mathrm{LB}}` (`eq:LSR_def`, `main.tex:224`) and latency upper bound
  `T_k^{\mathrm{Tot},\mathrm{UB}}` (`eq:total_latency_upperbound`, `main.tex:219`).
* `Papers.arxiv_2504_09437.p2Feasible_imp_p1FeasibleOver`, `optValPOver_le_optValP2`,
  `optValP_eq_optValP2`: Robustness of the conservative reformulation `(P.2)` (`main.tex:233-241`).
-/

public section

namespace Papers.arxiv_2504_09437

open scoped BigOperators

variable {K : ℕ}

/-! ### Equivalence of `(P)` and `(P.1)` (`main.tex:207-215`) -/

/-- Every `(P)`-feasible point lifts to a `(P.1)`-feasible point with
`t_k^{\mathrm{Th}} = T_k^{\mathrm{Tot}}` and identical objective value. -/
theorem pFeasibleOver_lift_p1 {sys : SystemParams K} {U : Fin K → Set (Fin K → ℝ)}
    {p f α : Fin K → ℝ} (h : IsPFeasibleOver sys U p f α) :
    IsP1FeasibleOver sys U p f α (fun k ↦ totalLatencyOver sys (U k) p f α k) :=
  ⟨h, fun _ ↦ le_rfl⟩

/-- Every `(P.1)`-feasible point projects to a `(P)`-feasible point with objective at most
`\sum_k t_k^{\mathrm{Th}}`. -/
theorem systemLatencyOver_le_sum_tTh {sys : SystemParams K} {U : Fin K → Set (Fin K → ℝ)}
    {p f α tTh : Fin K → ℝ} (h : IsP1FeasibleOver sys U p f α tTh) :
    systemLatencyOver sys U p f α ≤ ∑ k, tTh k :=
  Finset.sum_le_sum fun k _ ↦ h.latency_le k

/-- Exact equality of optimal objective values between `(P)` and `(P.1)` (`main.tex:207-215`). -/
theorem optValPOver_eq_optValP1Over (sys : SystemParams K) (U : Fin K → Set (Fin K → ℝ)) :
    optValPOver sys U = optValP1Over sys U := by
  apply le_antisymm
  · refine le_csInf (p1ObjSet_nonempty_bddBelow sys U).1 ?_
    rintro v ⟨p, f, α, tTh, hfeas, rfl⟩
    exact le_trans
      (csInf_le (pObjSet_nonempty_bddBelow sys U).2 ⟨p, f, α, hfeas.base, rfl⟩)
      (systemLatencyOver_le_sum_tTh hfeas)
  · refine le_csInf (pObjSet_nonempty_bddBelow sys U).1 ?_
    rintro v ⟨p, f, α, hfeas, rfl⟩
    exact csInf_le (p1ObjSet_nonempty_bddBelow sys U).2
      ⟨p, f, α, fun k ↦ totalLatencyOver sys (U k) p f α k,
        pFeasibleOver_lift_p1 hfeas, rfl⟩

/-- Optimal value equality between `(P)` and `(P.1)` under the full CSI uncertainty box. -/
theorem optValP_eq_optValP1 (sys : SystemParams K) : optValP sys = optValP1 sys :=
  optValPOver_eq_optValP1Over sys _

/-- A feasible tuple `(p, f, α, tTh)` is globally optimal for `(P.1)` if and only if `(p, f, α)` is
globally optimal for `(P)` and every epigraph constraint `T_k^{\mathrm{Tot}} ≤ t_k^{\mathrm{Th}}`
is tight (`main.tex:207-215`). -/
theorem isGlobalMinP1Over_iff {sys : SystemParams K} {U : Fin K → Set (Fin K → ℝ)}
    {p f α tTh : Fin K → ℝ} :
    (IsP1FeasibleOver sys U p f α tTh ∧
      ∀ p' f' α' tTh', IsP1FeasibleOver sys U p' f' α' tTh' → ∑ k, tTh k ≤ ∑ k, tTh' k) ↔
    (IsPFeasibleOver sys U p f α ∧
      (∀ p' f' α', IsPFeasibleOver sys U p' f' α' →
        systemLatencyOver sys U p f α ≤ systemLatencyOver sys U p' f' α') ∧
      ∀ k, tTh k = totalLatencyOver sys (U k) p f α k) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hsum_eq : ∑ k, totalLatencyOver sys (U k) p f α k = ∑ k, tTh k := by
      apply le_antisymm
      · exact systemLatencyOver_le_sum_tTh hfeas
      · exact hmin p f α _ (pFeasibleOver_lift_p1 hfeas.base)
    have htight : ∀ k, tTh k = totalLatencyOver sys (U k) p f α k := by
      have hdiff : ∑ k ∈ Finset.univ, (tTh k - totalLatencyOver sys (U k) p f α k) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        sub_nonneg.mpr (hfeas.latency_le k)).mp hdiff
      intro k
      linarith [hzero k (Finset.mem_univ k)]
    refine ⟨hfeas.base, ?_, htight⟩
    intro p' f' α' hfeas'
    calc
      systemLatencyOver sys U p f α = ∑ k, tTh k := hsum_eq
      _ ≤ ∑ k, totalLatencyOver sys (U k) p' f' α' k :=
        hmin p' f' α' _ (pFeasibleOver_lift_p1 hfeas')
  · rintro ⟨hfeas, hmin, htight⟩
    refine ⟨⟨hfeas, fun k ↦ by rw [htight k]⟩, ?_⟩
    intro p' f' α' tTh' hfeas'
    have hsum : ∑ k, tTh k = systemLatencyOver sys U p f α :=
      Finset.sum_congr rfl fun k _ ↦ htight k
    rw [hsum]
    exact le_trans (hmin p' f' α' hfeas'.base) (systemLatencyOver_le_sum_tTh hfeas')

/-! ### Worst-Case EVE Wiretap Rate and Conservative Secrecy-Rate Bounds (`main.tex:217-241`) -/

/-- The worst-case CSI perturbation for user `k` inside `[-\epsilon, \epsilon]^K`: `+\epsilon` on
coordinate `k` and `-\epsilon` on all jamming/interfering coordinates `j \ne k`. -/
@[expose]
noncomputable def worstCasePerturbation (sys : SystemParams K) (k : Fin K) : Fin K → ℝ :=
  fun j ↦ if j = k then sys.maxError else -sys.maxError

/-- `worstCasePerturbation sys k` belongs to `uncertaintyBox sys.maxError`. -/
theorem worstCasePerturbation_mem_uncertaintyBox (sys : SystemParams K) (k : Fin K) :
    worstCasePerturbation sys k ∈ uncertaintyBox sys.maxError := by
  intro j
  dsimp only [worstCasePerturbation]
  split_ifs
  · rw [abs_of_nonneg sys.maxError_nonneg]
  · rw [abs_neg, abs_of_nonneg sys.maxError_nonneg]

/-- At `worstCasePerturbation sys k`, EVE's wiretap rate attains `eveRateUB` (`eq:UR_EVE`). -/
theorem eveRateAt_worstCasePerturbation (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) :
    eveRateAt sys p (worstCasePerturbation sys k) k = eveRateUB sys p k := by
  rw [eveRateUB_eq_eveRate]
  apply eveRateAt_congr
  intro j
  dsimp only [worstCasePerturbation]
  split_ifs with hjk
  · subst hjk
    rfl
  · rw [← sub_eq_add_neg]
    rfl

/-- Pointwise conservative upper bound (`eq:UR_EVE`, `main.tex:229`): for every nonnegative power
vector `p` and every CSI perturbation `\Delta \in [-\epsilon, \epsilon]^K`,
`R_k^{\mathrm{EVE}}(\tilde{g} + \Delta) ≤ R_k^{\mathrm{EVE},\mathrm{UB}}`. -/
theorem eveRateAt_le_eveRateUB (sys : SystemParams K) {p Δ : Fin K → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hΔ : Δ ∈ uncertaintyBox sys.maxError) (k : Fin K) :
    eveRateAt sys p Δ k ≤ eveRateUB sys p k := by
  rw [eveRateUB_eq_eveRate]
  have hbound := fun j ↦ gMinus_le_perturbed_and_le_gPlus sys hΔ j
  refine eveRate_mono sys hp
    (fun j ↦ le_trans (gMinus_nonneg sys j) (hbound j).1)
    (fun j ↦ by by_cases h : j = k <;> simp [h, gPlus_nonneg, gMinus_nonneg]) ?_ ?_
  · simp only [↓reduceIte]
    exact (hbound k).2
  · intro j hjk
    simp only [hjk, ↓reduceIte]
    exact (hbound j).1

/-- For any nonempty uncertainty subset `U \subseteq [-\epsilon, \epsilon]^K`, the worst-case EVE
wiretap rate over `U` is bounded above by `R_k^{\mathrm{EVE},\mathrm{UB}}`. -/
theorem worstCaseEveRateOver_le_eveRateUB (sys : SystemParams K) {U : Set (Fin K → ℝ)}
    {p : Fin K → ℝ} (hU_ne : U.Nonempty) (hU_sub : U ⊆ uncertaintyBox sys.maxError)
    (hp : ∀ j, 0 ≤ p j) (k : Fin K) :
    worstCaseEveRateOver sys U p k ≤ eveRateUB sys p k :=
  worstCaseEveRateOver_le_of_forall sys hU_ne fun _ hΔ ↦
    eveRateAt_le_eveRateUB sys hp (hU_sub hΔ) k

/-- Over the full uncertainty box `[-\epsilon, \epsilon]^K`, the worst-case EVE wiretap rate
attains exact equality with `R_k^{\mathrm{EVE},\mathrm{UB}}`. -/
theorem worstCaseEveRate_eq_eveRateUB (sys : SystemParams K) {p : Fin K → ℝ}
    (hp : ∀ j, 0 ≤ p j) (k : Fin K) :
    worstCaseEveRate sys p k = eveRateUB sys p k := by
  apply le_antisymm
  · exact worstCaseEveRateOver_le_eveRateUB sys
      ⟨0, zero_mem_uncertaintyBox sys.maxError_nonneg⟩ Set.Subset.rfl hp k
  · have hbdd : BddAbove ((fun Δ ↦ eveRateAt sys p Δ k) '' uncertaintyBox sys.maxError) := by
      refine ⟨eveRateUB sys p k, ?_⟩
      rintro _ ⟨Δ, hΔ, rfl⟩
      exact eveRateAt_le_eveRateUB sys hp hΔ k
    rw [← eveRateAt_worstCasePerturbation sys p k]
    exact le_csSup hbdd ⟨worstCasePerturbation sys k,
      worstCasePerturbation_mem_uncertaintyBox sys k, rfl⟩

/-- Conservative secrecy-rate lower bound (`eq:LSR_def`, `main.tex:224`): for any nonempty
`U \subseteq [-\epsilon, \epsilon]^K`, `SR_k^{\mathrm{LB}} ≤ SR_k(U)`. -/
theorem secrecyRateLB_le_secrecyRateOver (sys : SystemParams K) {U : Set (Fin K → ℝ)}
    {p : Fin K → ℝ} (hU_ne : U.Nonempty) (hU_sub : U ⊆ uncertaintyBox sys.maxError)
    (hp : ∀ j, 0 ≤ p j) (k : Fin K) :
    secrecyRateLB sys p k ≤ secrecyRateOver sys U p k :=
  secrecyRateLB_le_secrecyRateOver_of_le sys
    (worstCaseEveRateOver_le_eveRateUB sys hU_ne hU_sub hp k)

/-- Under the literal single-coordinate uncertainty set `singleCoordBox k \epsilon`,
`SR_k^{\mathrm{LB}}` is a conservative lower bound on `SR_k`. -/
theorem secrecyRateLB_le_secrecyRate_singleCoord (sys : SystemParams K) {p : Fin K → ℝ}
    (hp : ∀ j, 0 ≤ p j) (k : Fin K) :
    secrecyRateLB sys p k ≤ secrecyRateOver sys (singleCoordBox k sys.maxError) p k :=
  secrecyRateLB_le_secrecyRateOver sys
    ⟨0, zero_mem_singleCoordBox k sys.maxError_nonneg⟩
    (singleCoordBox_subset_uncertaintyBox k sys.maxError_nonneg) hp k

/-- Over the full uncertainty box `[-\epsilon, \epsilon]^K`, `SR_k = SR_k^{\mathrm{LB}}`. -/
theorem secrecyRate_eq_secrecyRateLB (sys : SystemParams K) {p : Fin K → ℝ}
    (hp : ∀ j, 0 ≤ p j) (k : Fin K) :
    secrecyRate sys p k = secrecyRateLB sys p k :=
  secrecyRate_eq_secrecyRateLB_of_eq sys (worstCaseEveRate_eq_eveRateUB sys hp k)

/-- Conservative latency upper bound (`eq:total_latency_upperbound`, `main.tex:219, 241`): for any
binary offloading choice and nonempty `U \subseteq [-\epsilon, \epsilon]^K`, if
`0 < SR_k^{\mathrm{LB}}` whenever `\alpha_k = 1`, then
`T_k^{\mathrm{Tot}} ≤ T_k^{\mathrm{Tot},\mathrm{UB}}`. -/
theorem totalLatencyOver_le_totalLatencyUB (sys : SystemParams K) {U : Set (Fin K → ℝ)}
    {p f α : Fin K → ℝ} {k : Fin K} (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ uncertaintyBox sys.maxError) (hp : ∀ j, 0 ≤ p j)
    (hα : α k = 0 ∨ α k = 1) (hsr : α k = 1 → 0 < secrecyRateLB sys p k) :
    totalLatencyOver sys U p f α k ≤ totalLatencyUB sys p f α k := by
  rcases hα with h0 | h1
  · rw [totalLatencyOver_of_zero sys U p f α h0, totalLatencyUB_of_zero sys p f α h0]
  · rw [totalLatencyOver_of_one sys U p f α h1, totalLatencyUB_of_one sys p f α h1]
    have hlb_pos : 0 < secrecyRateLB sys p k := hsr h1
    have hsr_le : secrecyRateLB sys p k ≤ secrecyRateOver sys U p k :=
      secrecyRateLB_le_secrecyRateOver sys hU_ne hU_sub hp k
    have htra := transmissionLatency_anti sys hlb_pos hsr_le k
    linarith

/-- Over the full uncertainty box `[-\epsilon, \epsilon]^K`,
`T_k^{\mathrm{Tot}} = T_k^{\mathrm{Tot},\mathrm{UB}}`. -/
theorem totalLatency_eq_totalLatencyUB (sys : SystemParams K) {p f α : Fin K → ℝ}
    (hp : ∀ j, 0 ≤ p j) (k : Fin K) :
    totalLatency sys p f α k = totalLatencyUB sys p f α k :=
  totalLatency_eq_totalLatencyUB_of_secrecy_eq sys p f α
    (secrecyRate_eq_secrecyRateLB sys hp k)

/-- Robustness of `(P.2)` (`main.tex:241`): every `(P.2)`-feasible tuple is feasible for `(P.1)`
under any family of nonempty uncertainty subsets `U k \subseteq [-\epsilon, \epsilon]^K`. -/
theorem p2Feasible_imp_p1FeasibleOver {sys : SystemParams K} {U : Fin K → Set (Fin K → ℝ)}
    {p f α tTh : Fin K → ℝ}
    (hU_ne : ∀ k, (U k).Nonempty) (hU_sub : ∀ k, U k ⊆ uncertaintyBox sys.maxError)
    (h : IsP2Feasible sys p f α tTh) :
    IsP1FeasibleOver sys U p f α tTh := by
  refine ⟨⟨h.power_nonneg, h.power_le_max, h.comp_cap, h.binary, h.alloc_pos, ?_⟩, ?_⟩
  · intro k hk
    exact lt_of_lt_of_le (h.secrecyLB_pos k hk)
      (secrecyRateLB_le_secrecyRateOver sys (hU_ne k) (hU_sub k) h.power_nonneg k)
  · intro k
    exact le_trans
      (totalLatencyOver_le_totalLatencyUB sys (hU_ne k) (hU_sub k) h.power_nonneg
        (h.binary k) (h.secrecyLB_pos k))
      (h.latencyUB_le k)

/-- Realized-channel robustness (`main.tex:241`): enforcing
`T_k^{\mathrm{Tot},\mathrm{UB}} ≤ t_k^{\mathrm{Th}}` in `(P.2)` guarantees that for every
realized CSI error vector `\Delta \in [-\epsilon, \epsilon]^K`, the actual latency
`T_k^{\mathrm{Tot}}(\tilde{g} + \Delta)` remains at most `t_k^{\mathrm{Th}}`. -/
theorem p2Feasible_actualLatency_le {sys : SystemParams K} {p f α tTh Δ : Fin K → ℝ}
    (h : IsP2Feasible sys p f α tTh) (hΔ : Δ ∈ uncertaintyBox sys.maxError) (k : Fin K) :
    totalLatencyOver sys {Δ} p f α k ≤ tTh k := by
  have hp1 := p2Feasible_imp_p1FeasibleOver (U := fun _ ↦ {Δ})
    (fun _ ↦ Set.singleton_nonempty Δ) (fun _ ↦ Set.singleton_subset_iff.mpr hΔ) h
  exact hp1.latency_le k

/-- The optimal value of `(P.2)` upper-bounds the optimal values of `(P)` and `(P.1)` over any
nonempty uncertainty subsets `U k \subseteq [-\epsilon, \epsilon]^K`. -/
theorem optValPOver_le_optValP2 (sys : SystemParams K) {U : Fin K → Set (Fin K → ℝ)}
    (hU_ne : ∀ k, (U k).Nonempty) (hU_sub : ∀ k, U k ⊆ uncertaintyBox sys.maxError) :
    optValPOver sys U ≤ optValP2 sys := by
  rw [optValPOver_eq_optValP1Over]
  refine le_csInf (p2ObjSet_nonempty_bddBelow sys).1 ?_
  rintro v ⟨p, f, α, tTh, hfeas, rfl⟩
  exact csInf_le (p1ObjSet_nonempty_bddBelow sys U).2
    ⟨p, f, α, tTh, p2Feasible_imp_p1FeasibleOver hU_ne hU_sub hfeas, rfl⟩

/-- Over the full uncertainty box `[-\epsilon, \epsilon]^K`, `(P.2)` is equivalent to `(P.1)`. -/
theorem isP2Feasible_iff_isP1Feasible {sys : SystemParams K} {p f α tTh : Fin K → ℝ} :
    IsP2Feasible sys p f α tTh ↔ IsP1Feasible sys p f α tTh := by
  constructor
  · exact p2Feasible_imp_p1FeasibleOver
      (fun _ ↦ ⟨0, zero_mem_uncertaintyBox sys.maxError_nonneg⟩)
      (fun _ ↦ Set.Subset.rfl)
  · intro h
    refine ⟨h.base.power_nonneg, h.base.power_le_max, h.base.comp_cap, h.base.binary,
      h.base.alloc_pos, ?_, ?_⟩
    · intro k hk
      rw [← secrecyRate_eq_secrecyRateLB sys h.base.power_nonneg k]
      exact h.base.secrecy_pos k hk
    · intro k
      rw [← totalLatency_eq_totalLatencyUB sys h.base.power_nonneg k]
      exact h.latency_le k

/-- Over the full uncertainty box `[-\epsilon, \epsilon]^K`, `optValP = optValP2`. -/
theorem optValP_eq_optValP2 (sys : SystemParams K) : optValP sys = optValP2 sys := by
  rw [optValP_eq_optValP1]
  exact optValP1_eq_optValP2_of_iff sys fun _ _ _ _ ↦ isP2Feasible_iff_isP1Feasible

end Papers.arxiv_2504_09437
