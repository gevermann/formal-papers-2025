module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Yuanwei Liu,
   and Zhiguo Ding, "Capacity Characterization of Pinching-Antenna Systems", arXiv:2506.14298 (v1),
   https://arxiv.org/abs/2506.14298v1. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2506_14298.MultiPinchUplink

/-!
# PASS-Enabled Downlink Capacity and OMA Rate Regions (`arXiv:2506.14298`)

Characterization of the two-user downlink broadcast channel (BC) for a pinching-antenna system
(PASS) via the uplink–downlink duality framework, covering Section IV:

1. **Uplink–downlink duality and capacity region overview (Section IV-A)**: power-allocation
   union operator over $P_1 + P_2 = P$ (and power-budget equivalence with $P_1 + P_2 \le P$),
   conventional fixed-antenna downlink capacity region $\mathcal{C}_{\mathrm{f}}^{\mathrm{D}}$,
   beamformer-specific downlink capacity region $\mathcal{C}^{\mathrm{D}}(\mathbf{q})$, overall
   PASS downlink capacity region $\mathcal{C}^{\mathrm{D}}$, and the duality identity
   $\mathcal{C}^{\mathrm{D}} = \mathrm{Conv}(\bigcup_{P_1 + P_2 = P} \mathcal{C}^{\mathrm{U}})$.
2. **Single-pinch downlink capacity and OMA rate regions (Section IV-B)**: single-pinch
   downlink capacity region $\mathcal{C}_{\mathrm{S}}^{\mathrm{D}}$, closed-form rate-profile
   representation, TDMA and FDMA regions $\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{D}}$ and
   $\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{D}}$, and the inclusion chain
   $\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{D}} \subseteq
   \mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{D}}
   \subseteq \mathcal{C}_{\mathrm{S}}^{\mathrm{D}}$ alongside
   $\mathcal{C}_{\mathrm{f}}^{\mathrm{D}} \subseteq \mathcal{C}_{\mathrm{S}}^{\mathrm{D}}$.
3. **Multiple-pinch downlink capacity bounds, OMA regions, inclusion chain, and asymptotics
   (Section IV-C)**: inner and outer bounds $\mathcal{C}_{\mathrm{M},\mathrm{IB}}^{\mathrm{D}}
   \subseteq \mathcal{C}_{\mathrm{M}}^{\mathrm{D}}
   \subseteq \mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{D}}$, TDMA region
   $\mathcal{R}_{\mathrm{M},\mathrm{T}}^{\mathrm{D}}$, FDMA region
   $\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{D}}$ and inner bound
   $\mathcal{R}_{\mathrm{M},\mathrm{F},\mathrm{IB}}^{\mathrm{D}}$, the full inclusion chain
   $\mathcal{R}_{\mathrm{M},\mathrm{T}}^{\mathrm{D}} \subseteq
   \mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{D}} \subseteq
   \mathcal{C}_{\mathrm{M}}^{\mathrm{D}}
   \subseteq \mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{D}}$, and asymptotic collapse to
   $\{(0, 0)\}$ as $N \to \infty$.

## Main declarations

- `downlinkPowerUnion`, `downlinkPowerBudgetUnion`,
  `downlinkPowerBudgetUnion_eq_downlinkPowerUnion`, `convexHull_biUnion_convexHull`
  (in `Papers.arxiv_2506_14298`).
- `fixedDownlinkCapacityRegion`, `downlinkSpecificCapacityRegion`, `downlinkCapacityRegion`,
  `zero_mem_downlinkCapacityRegion`, `iUnion_feasible_downlinkSpecificCapacityRegion_eq`,
  `downlinkCapacityRegion_eq_convexHull_biUnion_powerUnion`,
  `downlinkCapacityRegion_eq_convexHull_powerUnion`,
  `downlinkCapacityRegion_eq_convexHull_powerBudgetUnion`,
  `fixedDownlinkCapacityRegion_subset_downlinkCapacityRegion_single`.
- `singlePinchDownlinkCapacityRegion`,
  `singlePinchDownlinkCapacityRegion_eq_downlinkCapacityRegion`,
  `singlePinchDownlinkCapacityRegion_eq_closedForm`, `singlePinchDownlinkTDMARegion`,
  `singlePinchDownlinkFDMARegion`, `singlePinchDownlinkFDMARegion_eq_closedForm`,
  `singlePinchDownlink_region_inclusion_chain`,
  `singlePinchDownlinkTDMARegion_eq_multiPinchDownlinkTDMARegion`,
  `singlePinchDownlinkFDMARegion_eq_multiPinchDownlinkFDMARegion`.
- `multiPinchDownlinkCapacityRegion`, `multiPinchDownlinkInnerBoundOfBeamformers`,
  `multiPinchDownlinkOuterBound`, `multiPinchDownlinkInnerBound_subset_downlinkCapacityRegion`,
  `downlinkCapacityRegion_subset_multiPinchDownlinkOuterBound`,
  `multiPinchDownlinkTDMARegion`, `zero_mem_multiPinchDownlinkTDMARegion`,
  `multiPinchDownlinkFDMARegion`, `zero_mem_multiPinchDownlinkFDMARegion`,
  `multiPinchDownlinkFDMAInnerBoundOfBeamformers`,
  `multiPinchDownlinkFDMARegion_subset_multiPinchDownlinkCapacityRegion`,
  `multiPinchDownlink_region_inclusion_chain`,
  `downlinkCapacityRegion_subset_uplinkCapacityRegion_diag`,
  `downlinkCapacityRegion_subset_closedBall_asymptoticRateRadius`,
  `spacingDownlinkCapacityRegion`, `zero_mem_spacingDownlinkCapacityRegion`,
  `spacingMultiPinchDownlinkFDMARegion`, `zero_mem_spacingMultiPinchDownlinkFDMARegion`,
  `tendsto_zero_of_mem_spacingDownlinkCapacityRegion`,
  `tendsto_zero_of_mem_spacingMultiPinchDownlinkFDMARegion`,
  `tendsto_zero_of_mem_downlinkCapacityRegion`,
  `tendsto_zero_of_mem_multiPinchDownlinkFDMARegion`,
  `tendsto_zero_of_mem_multiPinchDownlinkTDMARegion`,
  `isAdmissible_expandingWaveguideSeq`,
  `nonempty_isFeasibleBeamformer_expandingWaveguideSeq`,
  `exists_pos_rate_mem_expanding_and_spacing`,
  `exists_pos_rate_mem_multiPinchTDMARegion_expanding`,
  `exists_pos_rate_mem_multiPinchDownlinkTDMARegion_expanding`,
  `asymptotic_benchConfig_nonvacuous`.

## Source correspondence

In `Manuscript.tex` (`arXiv:2506.14298v1`):
- Section IV-A: `fixedDownlinkCapacityRegion`,
  `downlinkSpecificCapacityRegion`, `downlinkCapacityRegion`,
  `downlinkCapacityRegion_eq_convexHull_biUnion_powerUnion`,
  `downlinkCapacityRegion_eq_convexHull_powerUnion`.
- Table II and Section IV-B:
  `singlePinchDownlinkCapacityRegion`, `singlePinchDownlinkCapacityRegion_eq_closedForm`,
  `singlePinchDownlinkTDMARegion`, `singlePinchDownlinkFDMARegion`,
  `singlePinchDownlinkFDMARegion_eq_closedForm`, `singlePinchDownlink_region_inclusion_chain`,
  `singlePinchDownlinkTDMARegion_eq_multiPinchDownlinkTDMARegion`,
  `singlePinchDownlinkFDMARegion_eq_multiPinchDownlinkFDMARegion`.
- Section IV-C:
  `multiPinchDownlinkCapacityRegion`, `multiPinchDownlinkInnerBoundOfBeamformers`,
  `multiPinchDownlinkOuterBound`, `multiPinchDownlinkTDMARegion`,
  `multiPinchDownlinkFDMARegion`, `multiPinchDownlinkFDMAInnerBoundOfBeamformers`,
  `multiPinchDownlink_region_inclusion_chain`, `spacingDownlinkCapacityRegion`,
  `spacingMultiPinchDownlinkFDMARegion`, `tendsto_zero_of_mem_downlinkCapacityRegion`,
  `tendsto_zero_of_mem_multiPinchDownlinkFDMARegion`,
  `tendsto_zero_of_mem_multiPinchDownlinkTDMARegion`,
  `asymptotic_benchConfig_nonvacuous`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_14298

open scoped Topology
open Filter

/-! ### Uplink–downlink duality power-union operators (Section IV-A) -/

/-- Union of dual uplink regions over all nonnegative power splits $P_1 + P_2 = P$. -/
def downlinkPowerUnion (P : ℝ) (F : ℝ → ℝ → Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ p ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = P}, F p.1 p.2

/-- Definitional unfolding of `downlinkPowerUnion`. -/
lemma downlinkPowerUnion_def (P : ℝ) (F : ℝ → ℝ → Set (ℝ × ℝ)) :
    downlinkPowerUnion P F =
      ⋃ p ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = P}, F p.1 p.2 := rfl

/-- Membership characterization for `downlinkPowerUnion`. -/
@[simp, grind =] theorem mem_downlinkPowerUnion_iff (P : ℝ) (F : ℝ → ℝ → Set (ℝ × ℝ))
    (r : ℝ × ℝ) :
    r ∈ downlinkPowerUnion P F ↔
      ∃ P₁ P₂ : ℝ, 0 ≤ P₁ ∧ 0 ≤ P₂ ∧ P₁ + P₂ = P ∧ r ∈ F P₁ P₂ := by
  simp only [downlinkPowerUnion_def, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Prod.exists]
  constructor
  · rintro ⟨P₁, P₂, ⟨hP₁, hP₂, hsum⟩, hr⟩
    exact ⟨P₁, P₂, hP₁, hP₂, hsum, hr⟩
  · rintro ⟨P₁, P₂, hP₁, hP₂, hsum, hr⟩
    exact ⟨P₁, P₂, ⟨hP₁, hP₂, hsum⟩, hr⟩

/-- Union of dual uplink regions over all nonnegative power allocations satisfying the total
transmit power budget $P_1 + P_2 \le P$. -/
def downlinkPowerBudgetUnion (P : ℝ) (F : ℝ → ℝ → Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ p ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ P}, F p.1 p.2

/-- Definitional unfolding of `downlinkPowerBudgetUnion`. -/
lemma downlinkPowerBudgetUnion_def (P : ℝ) (F : ℝ → ℝ → Set (ℝ × ℝ)) :
    downlinkPowerBudgetUnion P F =
      ⋃ p ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ P}, F p.1 p.2 := rfl

/-- Membership characterization for `downlinkPowerBudgetUnion`. -/
@[simp, grind =] theorem mem_downlinkPowerBudgetUnion_iff (P : ℝ) (F : ℝ → ℝ → Set (ℝ × ℝ))
    (r : ℝ × ℝ) :
    r ∈ downlinkPowerBudgetUnion P F ↔
      ∃ P₁ P₂ : ℝ, 0 ≤ P₁ ∧ 0 ≤ P₂ ∧ P₁ + P₂ ≤ P ∧ r ∈ F P₁ P₂ := by
  simp only [downlinkPowerBudgetUnion_def, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
    Prod.exists]
  constructor
  · rintro ⟨P₁, P₂, ⟨hP₁, hP₂, hsum⟩, hr⟩
    exact ⟨P₁, P₂, hP₁, hP₂, hsum, hr⟩
  · rintro ⟨P₁, P₂, hP₁, hP₂, hsum, hr⟩
    exact ⟨P₁, P₂, ⟨hP₁, hP₂, hsum⟩, hr⟩

/-- Pointwise inclusion on nonnegative power splits $P_1 + P_2 = P$ lifts to
`downlinkPowerUnion`. -/
lemma downlinkPowerUnion_mono {P : ℝ} {F G : ℝ → ℝ → Set (ℝ × ℝ)}
    (hFG : ∀ P₁ P₂ : ℝ, 0 ≤ P₁ → 0 ≤ P₂ → P₁ + P₂ = P → F P₁ P₂ ⊆ G P₁ P₂) :
    downlinkPowerUnion P F ⊆ downlinkPowerUnion P G := by
  intro r hr
  rw [mem_downlinkPowerUnion_iff] at hr ⊢
  rcases hr with ⟨P₁, P₂, hP₁, hP₂, hsum, hrF⟩
  exact ⟨P₁, P₂, hP₁, hP₂, hsum, hFG P₁ P₂ hP₁ hP₂ hsum hrF⟩

/-- Pointwise inclusion on nonnegative power splits $P_1 + P_2 = P$ lifts to the convex hull
of `downlinkPowerUnion`. -/
lemma convexHull_downlinkPowerUnion_mono {P : ℝ} {F G : ℝ → ℝ → Set (ℝ × ℝ)}
    (hFG : ∀ P₁ P₂ : ℝ, 0 ≤ P₁ → 0 ≤ P₂ → P₁ + P₂ = P → F P₁ P₂ ⊆ G P₁ P₂) :
    convexHull ℝ (downlinkPowerUnion P F) ⊆ convexHull ℝ (downlinkPowerUnion P G) :=
  convexHull_mono (downlinkPowerUnion_mono hFG)

/-- Whenever `F` is coordinatewise power-monotone, the budget union $P_1 + P_2 \le P$ coincides
with the equality union $P_1 + P_2 = P$. -/
theorem downlinkPowerBudgetUnion_eq_downlinkPowerUnion (P : ℝ) (F : ℝ → ℝ → Set (ℝ × ℝ))
    (hmono : ∀ P₁ P₂ P₁' P₂' : ℝ,
      0 ≤ P₁ → P₁ ≤ P₁' → 0 ≤ P₂ → P₂ ≤ P₂' → F P₁ P₂ ⊆ F P₁' P₂') :
    downlinkPowerBudgetUnion P F = downlinkPowerUnion P F := by
  ext r
  simp only [mem_downlinkPowerBudgetUnion_iff, mem_downlinkPowerUnion_iff]
  constructor
  · rintro ⟨P₁, P₂, hP₁, hP₂, hle, hr⟩
    refine ⟨P - P₂, P₂, by linarith, hP₂, by ring, ?_⟩
    exact hmono P₁ P₂ (P - P₂) P₂ hP₁ (by linarith) hP₂ le_rfl hr
  · rintro ⟨P₁, P₂, hP₁, hP₂, heq, hr⟩
    exact ⟨P₁, P₂, hP₁, hP₂, heq.le, hr⟩

/-- Commutation of outer `convexHull ℝ` with an indexed union of inner convex hulls:
$\mathrm{Conv}(\bigcup_{p \in S} \mathrm{Conv}(G(p))) = \mathrm{Conv}(\bigcup_{p \in S} G(p))$. -/
theorem convexHull_biUnion_convexHull {ι : Type*} (S : Set ι) (G : ι → Set (ℝ × ℝ)) :
    convexHull ℝ (⋃ p ∈ S, convexHull ℝ (G p)) = convexHull ℝ (⋃ p ∈ S, G p) := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro r hr
    simp only [Set.mem_iUnion, exists_prop] at hr
    rcases hr with ⟨p, hp, hrp⟩
    exact convexHull_mono (Set.subset_biUnion_of_mem hp) hrp
  · refine convexHull_mono ?_
    intro r hr
    simp only [Set.mem_iUnion, exists_prop] at hr ⊢
    rcases hr with ⟨p, hp, hrp⟩
    exact ⟨p, hp, subset_convexHull ℝ _ hrp⟩

/-! ### Downlink capacity regions and uplink–downlink duality (Section IV-A) -/

/-- Conventional fixed-antenna downlink capacity region
$\mathcal{C}_{\mathrm{f}}^{\mathrm{D}} \triangleq \bigcup_{P_1 + P_2 = P}
\mathcal{C}_{\mathrm{f}}^{\mathrm{U}}$. -/
def fixedDownlinkCapacityRegion (c : WaveguideConfig) (P : ℝ) : Set (ℝ × ℝ) :=
  downlinkPowerUnion P (fixedCapacityRegion c)

/-- Definitional unfolding of `fixedDownlinkCapacityRegion`. -/
lemma fixedDownlinkCapacityRegion_def (c : WaveguideConfig) (P : ℝ) :
    fixedDownlinkCapacityRegion c P = downlinkPowerUnion P (fixedCapacityRegion c) := rfl

/-- Beamformer-specific PASS downlink capacity region
$\mathcal{C}^{\mathrm{D}}(\mathbf{q}) \triangleq \bigcup_{P_1 + P_2 = P}
\mathcal{C}^{\mathrm{U}}(\mathbf{q})$. -/
def downlinkSpecificCapacityRegion (c : WaveguideConfig) {N : ℕ} (P : ℝ)
    (q : Fin N → ℝ) : Set (ℝ × ℝ) :=
  downlinkPowerUnion P (fun P₁ P₂ ↦ uplinkSpecificCapacityRegion c P₁ P₂ q)

/-- Definitional unfolding of `downlinkSpecificCapacityRegion`. -/
lemma downlinkSpecificCapacityRegion_def (c : WaveguideConfig) {N : ℕ} (P : ℝ)
    (q : Fin N → ℝ) :
    downlinkSpecificCapacityRegion c P q =
      downlinkPowerUnion P (fun P₁ P₂ ↦ uplinkSpecificCapacityRegion c P₁ P₂ q) := rfl

/-- Overall PASS downlink capacity region
$\mathcal{C}^{\mathrm{D}} \triangleq \mathrm{Conv}\left(\bigcup_{\mathbf{q} \in \mathcal{P}}
\mathcal{C}^{\mathrm{D}}(\mathbf{q})\right)$. -/
def downlinkCapacityRegion (c : WaveguideConfig) (N : ℕ) (P : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ
    (⋃ q ∈ {q : Fin N → ℝ | IsFeasibleBeamformer c q}, downlinkSpecificCapacityRegion c P q)

/-- Definitional unfolding of `downlinkCapacityRegion`. -/
lemma downlinkCapacityRegion_def (c : WaveguideConfig) (N : ℕ) (P : ℝ) :
    downlinkCapacityRegion c N P =
      convexHull ℝ
        (⋃ q ∈ {q : Fin N → ℝ | IsFeasibleBeamformer c q},
          downlinkSpecificCapacityRegion c P q) := rfl

/-- Convexity of the PASS downlink capacity region $\mathcal{C}^{\mathrm{D}}$. -/
theorem convex_downlinkCapacityRegion (c : WaveguideConfig) (N : ℕ) (P : ℝ) :
    Convex ℝ (downlinkCapacityRegion c N P) :=
  convex_convexHull ℝ _

/-- Swapping the union over feasible beamformers $\mathbf{q} \in \mathcal{P}$ and the union
over power splits $P_1 + P_2 = P$. -/
theorem iUnion_feasible_downlinkSpecificCapacityRegion_eq (c : WaveguideConfig) (N : ℕ)
    (P : ℝ) :
    (⋃ q ∈ {q : Fin N → ℝ | IsFeasibleBeamformer c q}, downlinkSpecificCapacityRegion c P q) =
      downlinkPowerUnion P
        (fun P₁ P₂ ↦ ⋃ q ∈ {q : Fin N → ℝ | IsFeasibleBeamformer c q},
          uplinkSpecificCapacityRegion c P₁ P₂ q) := by
  ext r
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, downlinkSpecificCapacityRegion_def,
    mem_downlinkPowerUnion_iff]
  constructor
  · rintro ⟨q, hq, P₁, P₂, hP₁, hP₂, hsum, hr⟩
    exact ⟨P₁, P₂, hP₁, hP₂, hsum, q, hq, hr⟩
  · rintro ⟨P₁, P₂, hP₁, hP₂, hsum, q, hq, hr⟩
    exact ⟨q, hq, P₁, P₂, hP₁, hP₂, hsum, hr⟩

/-- Intermediate step of uplink–downlink duality:
$\mathcal{C}^{\mathrm{D}} = \mathrm{Conv}\left(\bigcup_{P_1 + P_2 = P}
\mathrm{Conv}\left(\bigcup_{\mathbf{q} \in \mathcal{P}}
\mathcal{C}^{\mathrm{U}}(\mathbf{q})\right)\right)$. -/
theorem downlinkCapacityRegion_eq_convexHull_biUnion_powerUnion (c : WaveguideConfig) (N : ℕ)
    (P : ℝ) :
    downlinkCapacityRegion c N P =
      convexHull ℝ
        (downlinkPowerUnion P
          (fun P₁ P₂ ↦
            convexHull ℝ
              (⋃ q ∈ {q : Fin N → ℝ | IsFeasibleBeamformer c q},
                uplinkSpecificCapacityRegion c P₁ P₂ q))) := by
  rw [downlinkCapacityRegion_def, iUnion_feasible_downlinkSpecificCapacityRegion_eq]
  simpa only [downlinkPowerUnion_def] using
    (convexHull_biUnion_convexHull
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = P}
      (fun p ↦ ⋃ q ∈ {q : Fin N → ℝ | IsFeasibleBeamformer c q},
        uplinkSpecificCapacityRegion c p.1 p.2 q)).symm

/-- Uplink–downlink duality characterization of the PASS downlink capacity region:
$\mathcal{C}^{\mathrm{D}} = \mathrm{Conv}\left(\bigcup_{P_1 + P_2 = P}
\mathcal{C}^{\mathrm{U}}\right)$. -/
theorem downlinkCapacityRegion_eq_convexHull_powerUnion (c : WaveguideConfig) (N : ℕ)
    (P : ℝ) :
    downlinkCapacityRegion c N P =
      convexHull ℝ (downlinkPowerUnion P (uplinkCapacityRegion c N)) := by
  simpa only [downlinkPowerUnion_def, uplinkCapacityRegion_def] using
    downlinkCapacityRegion_eq_convexHull_biUnion_powerUnion c N P

/-- Whenever the feasible beamformer set is nonempty, `(0, 0)` belongs to
`downlinkCapacityRegion c N P` for `0 ≤ P` and `0 < c.σSq`. -/
theorem zero_mem_downlinkCapacityRegion (c : WaveguideConfig) (N : ℕ)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P : ℝ} (hP : 0 ≤ P) (hσ : 0 < c.σSq) :
    (0, 0) ∈ downlinkCapacityRegion c N P := by
  rw [downlinkCapacityRegion_eq_convexHull_powerUnion]
  refine subset_convexHull ℝ _ ?_
  rw [mem_downlinkPowerUnion_iff]
  exact ⟨P / 2, P / 2, by linarith, by linarith, by ring,
    zero_mem_uplinkCapacityRegion c N hne (by linarith) (by linarith) hσ⟩

/-- Equivalent budget-union form $\mathcal{C}^{\mathrm{D}} =
\mathrm{Conv}\left(\bigcup_{P_1 + P_2 \le P} \mathcal{C}^{\mathrm{U}}\right)$ under the BS
transmit power constraint $p_1 + p_2 \le P$. -/
theorem downlinkCapacityRegion_eq_convexHull_powerBudgetUnion (c : WaveguideConfig) (N : ℕ)
    (hσ : 0 < c.σSq) (P : ℝ) :
    downlinkCapacityRegion c N P =
      convexHull ℝ (downlinkPowerBudgetUnion P (uplinkCapacityRegion c N)) := by
  rw [downlinkCapacityRegion_eq_convexHull_powerUnion,
    downlinkPowerBudgetUnion_eq_downlinkPowerUnion P (uplinkCapacityRegion c N)
      (fun _ _ _ _ hP₁ h₁ hP₂ h₂ ↦ uplinkCapacityRegion_mono_power c N hP₁ hP₂ h₁ h₂ hσ)]

/-- Conventional fixed-antenna downlink capacity region nests inside the single-pinch PASS
downlink capacity region: $\mathcal{C}_{\mathrm{f}}^{\mathrm{D}} \subseteq
\mathcal{C}_{\mathrm{S}}^{\mathrm{D}}$. -/
theorem fixedDownlinkCapacityRegion_subset_downlinkCapacityRegion_single {c : WaveguideConfig}
    (hc : c.IsAdmissible) (P : ℝ) :
    fixedDownlinkCapacityRegion c P ⊆ downlinkCapacityRegion c 1 P := by
  rw [fixedDownlinkCapacityRegion_def, downlinkCapacityRegion_eq_convexHull_powerUnion]
  refine (downlinkPowerUnion_mono fun P₁ P₂ _ _ _ ↦
    fixedCapacityRegion_subset_uplinkCapacityRegion_single hc P₁ P₂).trans ?_
  exact subset_convexHull ℝ _

/-! ### Single-pinch downlink capacity and OMA rate regions (Section IV-B) -/

/-- Single-pinch PASS downlink capacity region $\mathcal{C}_{\mathrm{S}}^{\mathrm{D}}
\triangleq \mathrm{Conv}\left(\bigcup_{P_1 + P_2 = P} \mathcal{C}_{\mathrm{S}}^{\mathrm{U}}\right)$.
-/
def singlePinchDownlinkCapacityRegion (c : WaveguideConfig) (P : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (downlinkPowerUnion P (uplinkCapacityRegion c 1))

/-- Definitional unfolding of `singlePinchDownlinkCapacityRegion`. -/
lemma singlePinchDownlinkCapacityRegion_def (c : WaveguideConfig) (P : ℝ) :
    singlePinchDownlinkCapacityRegion c P =
      convexHull ℝ (downlinkPowerUnion P (uplinkCapacityRegion c 1)) := rfl

/-- Convexity of `singlePinchDownlinkCapacityRegion`. -/
theorem convex_singlePinchDownlinkCapacityRegion (c : WaveguideConfig) (P : ℝ) :
    Convex ℝ (singlePinchDownlinkCapacityRegion c P) :=
  convex_convexHull ℝ _

/-- Identification of `singlePinchDownlinkCapacityRegion c P` with
`downlinkCapacityRegion c 1 P`. -/
theorem singlePinchDownlinkCapacityRegion_eq_downlinkCapacityRegion (c : WaveguideConfig)
    (P : ℝ) :
    singlePinchDownlinkCapacityRegion c P = downlinkCapacityRegion c 1 P :=
  (downlinkCapacityRegion_eq_convexHull_powerUnion c 1 P).symm

/-- Closed-form rate-profile characterization of the single-pinch downlink capacity region
$\mathcal{C}_{\mathrm{S}}^{\mathrm{D}}$. -/
theorem singlePinchDownlinkCapacityRegion_eq_closedForm (c : WaveguideConfig)
    (hc : c.IsAdmissible) (P : ℝ) :
    singlePinchDownlinkCapacityRegion c P =
      convexHull ℝ
        (⋃ (P₁ : ℝ) (hP₁ : 0 ≤ P₁) (P₂ : ℝ) (hP₂ : 0 ≤ P₂) (_ : P₁ + P₂ = P),
          ⋃ ord : DecodingOrder, ⋃ α ∈ Set.Icc (0 : ℝ) 1,
            cornerBox c P₁ P₂ ord
              (singlePinchBeamformer (singlePinchOptPos c hc hP₁ hP₂ ord α))) := by
  rw [singlePinchDownlinkCapacityRegion_def]
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro r hr
    rw [mem_downlinkPowerUnion_iff] at hr
    rcases hr with ⟨P₁, P₂, hP₁, hP₂, hsum, hrU⟩
    rw [uplinkCapacityRegion_single_eq_convexHull_closedForm c hc hP₁ hP₂] at hrU
    refine convexHull_mono ?_ hrU
    intro y hy
    simp only [Set.mem_iUnion, exists_prop] at hy ⊢
    rcases hy with ⟨ord, α, hα, hybox⟩
    exact ⟨P₁, hP₁, P₂, hP₂, hsum, ord, α, hα, hybox⟩
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro r hr
    simp only [Set.mem_iUnion, exists_prop] at hr
    rcases hr with ⟨P₁, hP₁, P₂, hP₂, hsum, ord, α, hα, hrbox⟩
    have hrU : r ∈ uplinkCapacityRegion c 1 P₁ P₂ := by
      rw [uplinkCapacityRegion_single_eq_convexHull_closedForm c hc hP₁ hP₂]
      refine subset_convexHull ℝ _ ?_
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨ord, α, hα, hrbox⟩
    exact subset_convexHull ℝ _
      ((mem_downlinkPowerUnion_iff P (uplinkCapacityRegion c 1) r).mpr
        ⟨P₁, P₂, hP₁, hP₂, hsum, hrU⟩)

/-- Single-pinch downlink TDMA achievable rate region
$\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{D}} \triangleq
\mathrm{Conv}\left(\bigcup_{P_1 + P_2 = P}
\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{U}}\right)$. -/
def singlePinchDownlinkTDMARegion (c : WaveguideConfig) (P : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (downlinkPowerUnion P (singlePinchTDMARegion c))

/-- Definitional unfolding of `singlePinchDownlinkTDMARegion`. -/
lemma singlePinchDownlinkTDMARegion_def (c : WaveguideConfig) (P : ℝ) :
    singlePinchDownlinkTDMARegion c P =
      convexHull ℝ (downlinkPowerUnion P (singlePinchTDMARegion c)) := rfl

/-- Convexity of `singlePinchDownlinkTDMARegion`. -/
theorem convex_singlePinchDownlinkTDMARegion (c : WaveguideConfig) (P : ℝ) :
    Convex ℝ (singlePinchDownlinkTDMARegion c P) :=
  convex_convexHull ℝ _

/-- Single-pinch downlink FDMA achievable rate region
$\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{D}} \triangleq
\mathrm{Conv}\left(\bigcup_{P_1 + P_2 = P}
\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{U}}\right)$. -/
def singlePinchDownlinkFDMARegion (c : WaveguideConfig) (P : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (downlinkPowerUnion P (singlePinchFDMARegion c))

/-- Definitional unfolding of `singlePinchDownlinkFDMARegion`. -/
lemma singlePinchDownlinkFDMARegion_def (c : WaveguideConfig) (P : ℝ) :
    singlePinchDownlinkFDMARegion c P =
      convexHull ℝ (downlinkPowerUnion P (singlePinchFDMARegion c)) := rfl

/-- Convexity of `singlePinchDownlinkFDMARegion`. -/
theorem convex_singlePinchDownlinkFDMARegion (c : WaveguideConfig) (P : ℝ) :
    Convex ℝ (singlePinchDownlinkFDMARegion c P) :=
  convex_convexHull ℝ _

/-- Closed-form rate-profile characterization of the single-pinch downlink FDMA achievable rate
region $\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{D}}$. -/
theorem singlePinchDownlinkFDMARegion_eq_closedForm (c : WaveguideConfig)
    (hc : c.IsAdmissible) (P : ℝ) :
    singlePinchDownlinkFDMARegion c P =
      convexHull ℝ
        (⋃ (P₁ : ℝ) (hP₁ : 0 ≤ P₁) (P₂ : ℝ) (hP₂ : 0 ≤ P₂) (_ : P₁ + P₂ = P),
          ⋃ (ρF : ℝ) (hρ : ρF ∈ Set.Icc (0 : ℝ) 1), ⋃ αF ∈ Set.Icc (0 : ℝ) 1,
            fdmaBox c P₁ P₂ ρF
              (singlePinchBeamformer (singlePinchFDMAOptPos c hc hP₁ hP₂ hρ αF))) := by
  rw [singlePinchDownlinkFDMARegion_def]
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro r hr
    rw [mem_downlinkPowerUnion_iff] at hr
    rcases hr with ⟨P₁, P₂, hP₁, hP₂, hsum, hrU⟩
    rw [singlePinchFDMARegion_eq_convexHull_closedForm c hc hP₁ hP₂] at hrU
    refine convexHull_mono ?_ hrU
    intro y hy
    simp only [Set.mem_iUnion, exists_prop] at hy ⊢
    rcases hy with ⟨ρF, hρ, αF, hα, hybox⟩
    exact ⟨P₁, hP₁, P₂, hP₂, hsum, ρF, hρ, αF, hα, hybox⟩
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro r hr
    simp only [Set.mem_iUnion, exists_prop] at hr
    rcases hr with ⟨P₁, hP₁, P₂, hP₂, hsum, ρF, hρ, αF, hα, hrbox⟩
    have hrU : r ∈ singlePinchFDMARegion c P₁ P₂ := by
      rw [singlePinchFDMARegion_eq_convexHull_closedForm c hc hP₁ hP₂]
      refine subset_convexHull ℝ _ ?_
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨ρF, hρ, αF, hα, hrbox⟩
    exact subset_convexHull ℝ _
      ((mem_downlinkPowerUnion_iff P (singlePinchFDMARegion c) r).mpr
        ⟨P₁, P₂, hP₁, hP₂, hsum, hrU⟩)

/-- Single-pinch downlink TDMA region is nested in the FDMA region:
$\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{D}} \subseteq
\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{D}}$. -/
theorem singlePinchDownlinkTDMARegion_subset_singlePinchDownlinkFDMARegion
    {c : WaveguideConfig} (hc : c.IsAdmissible) (P : ℝ) :
    singlePinchDownlinkTDMARegion c P ⊆ singlePinchDownlinkFDMARegion c P :=
  convexHull_downlinkPowerUnion_mono fun _ _ hP₁ hP₂ _ ↦
    singlePinchTDMARegion_subset_singlePinchFDMARegion hc hP₁ hP₂

/-- Single-pinch downlink FDMA region is nested in the single-pinch downlink capacity region:
$\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{D}} \subseteq
\mathcal{C}_{\mathrm{S}}^{\mathrm{D}}$. -/
theorem singlePinchDownlinkFDMARegion_subset_singlePinchDownlinkCapacityRegion
    {c : WaveguideConfig} (hc : c.IsAdmissible) (P : ℝ) :
    singlePinchDownlinkFDMARegion c P ⊆ singlePinchDownlinkCapacityRegion c P :=
  convexHull_downlinkPowerUnion_mono fun _ _ hP₁ hP₂ _ ↦
    singlePinchFDMARegion_subset_uplinkCapacityRegion_single hc hP₁ hP₂

/-- Full single-pinch downlink inclusion chain:
$\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{D}} \subseteq
\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{D}}
\subseteq \mathcal{C}_{\mathrm{S}}^{\mathrm{D}}$
alongside
$\mathcal{C}_{\mathrm{f}}^{\mathrm{D}} \subseteq \mathcal{C}_{\mathrm{S}}^{\mathrm{D}}$. -/
theorem singlePinchDownlink_region_inclusion_chain {c : WaveguideConfig} (hc : c.IsAdmissible)
    (P : ℝ) :
    singlePinchDownlinkTDMARegion c P ⊆ singlePinchDownlinkFDMARegion c P ∧
      singlePinchDownlinkFDMARegion c P ⊆ singlePinchDownlinkCapacityRegion c P ∧
      fixedDownlinkCapacityRegion c P ⊆ singlePinchDownlinkCapacityRegion c P :=
  ⟨singlePinchDownlinkTDMARegion_subset_singlePinchDownlinkFDMARegion hc P,
    singlePinchDownlinkFDMARegion_subset_singlePinchDownlinkCapacityRegion hc P,
    (fixedDownlinkCapacityRegion_subset_downlinkCapacityRegion_single hc P).trans
      (singlePinchDownlinkCapacityRegion_eq_downlinkCapacityRegion c P).symm.subset⟩

/-! ### Multiple-pinch downlink capacity bounds, OMA regions, and asymptotics (Section IV-C) -/

/-- Multiple-pinch PASS downlink capacity region $\mathcal{C}_{\mathrm{M}}^{\mathrm{D}}
\triangleq \mathrm{Conv}\left(\bigcup_{P_1 + P_2 = P} \mathcal{C}_{\mathrm{M}}^{\mathrm{U}}\right)$.
-/
def multiPinchDownlinkCapacityRegion (c : WaveguideConfig) (N : ℕ) (P : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (downlinkPowerUnion P (uplinkCapacityRegion c N))

/-- Definitional unfolding of `multiPinchDownlinkCapacityRegion`. -/
lemma multiPinchDownlinkCapacityRegion_def (c : WaveguideConfig) (N : ℕ) (P : ℝ) :
    multiPinchDownlinkCapacityRegion c N P =
      convexHull ℝ (downlinkPowerUnion P (uplinkCapacityRegion c N)) := rfl

/-- Convexity of `multiPinchDownlinkCapacityRegion`. -/
theorem convex_multiPinchDownlinkCapacityRegion (c : WaveguideConfig) (N : ℕ) (P : ℝ) :
    Convex ℝ (multiPinchDownlinkCapacityRegion c N P) :=
  convex_convexHull ℝ _

/-- Identification of `multiPinchDownlinkCapacityRegion c N P` with
`downlinkCapacityRegion c N P`. -/
theorem multiPinchDownlinkCapacityRegion_eq_downlinkCapacityRegion (c : WaveguideConfig)
    (N : ℕ) (P : ℝ) :
    multiPinchDownlinkCapacityRegion c N P = downlinkCapacityRegion c N P :=
  (downlinkCapacityRegion_eq_convexHull_powerUnion c N P).symm

/-- Multiple-pinch downlink capacity inner bound
$\mathcal{C}_{\mathrm{M},\mathrm{IB}}^{\mathrm{D}} \triangleq
\mathrm{Conv}\left(\bigcup_{P_1 + P_2 = P}
\mathcal{C}_{\mathrm{M},\mathrm{IB}}^{\mathrm{U}}\right)$. -/
def multiPinchDownlinkInnerBoundOfBeamformers (c : WaveguideConfig) {N : ℕ} (P : ℝ)
    (qIB : ℝ → ℝ → DecodingOrder → ℝ → (Fin N → ℝ)) : Set (ℝ × ℝ) :=
  convexHull ℝ
    (downlinkPowerUnion P (fun P₁ P₂ ↦ uplinkInnerBoundOfBeamformers c P₁ P₂ (qIB P₁ P₂)))

/-- Definitional unfolding of `multiPinchDownlinkInnerBoundOfBeamformers`. -/
lemma multiPinchDownlinkInnerBoundOfBeamformers_def (c : WaveguideConfig) {N : ℕ} (P : ℝ)
    (qIB : ℝ → ℝ → DecodingOrder → ℝ → (Fin N → ℝ)) :
    multiPinchDownlinkInnerBoundOfBeamformers c P qIB =
      convexHull ℝ
        (downlinkPowerUnion P
          (fun P₁ P₂ ↦ uplinkInnerBoundOfBeamformers c P₁ P₂ (qIB P₁ P₂))) := rfl

/-- Convexity of `multiPinchDownlinkInnerBoundOfBeamformers`. -/
theorem convex_multiPinchDownlinkInnerBoundOfBeamformers (c : WaveguideConfig) {N : ℕ} (P : ℝ)
    (qIB : ℝ → ℝ → DecodingOrder → ℝ → (Fin N → ℝ)) :
    Convex ℝ (multiPinchDownlinkInnerBoundOfBeamformers c P qIB) :=
  convex_convexHull ℝ _

/-- Multiple-pinch downlink capacity outer bound
$\mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{D}} \triangleq
\mathrm{Conv}\left(\bigcup_{P_1 + P_2 = P}
\mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{U}}\right)$. -/
def multiPinchDownlinkOuterBound (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (downlinkPowerUnion P (uplinkOuterBound c N hc hne))

/-- Definitional unfolding of `multiPinchDownlinkOuterBound`. -/
lemma multiPinchDownlinkOuterBound_def (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P : ℝ) :
    multiPinchDownlinkOuterBound c N hc hne P =
      convexHull ℝ (downlinkPowerUnion P (uplinkOuterBound c N hc hne)) := rfl

/-- Convexity of `multiPinchDownlinkOuterBound`. -/
theorem convex_multiPinchDownlinkOuterBound (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P : ℝ) :
    Convex ℝ (multiPinchDownlinkOuterBound c N hc hne P) :=
  convex_convexHull ℝ _

/-- Multiple-pinch downlink capacity inner bound:
$\mathcal{C}_{\mathrm{M},\mathrm{IB}}^{\mathrm{D}}
\subseteq \mathcal{C}_{\mathrm{M}}^{\mathrm{D}}$. -/
theorem multiPinchDownlinkInnerBound_subset_downlinkCapacityRegion (c : WaveguideConfig)
    {N : ℕ} (hc : c.IsAdmissible) (P : ℝ)
    (qIB : ℝ → ℝ → DecodingOrder → ℝ → (Fin N → ℝ))
    (hqIB : ∀ P₁ P₂ : ℝ, 0 ≤ P₁ → 0 ≤ P₂ → P₁ + P₂ = P →
      ∀ ord : DecodingOrder, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        IsFeasibleBeamformer c (qIB P₁ P₂ ord α)) :
    multiPinchDownlinkInnerBoundOfBeamformers c P qIB ⊆
      multiPinchDownlinkCapacityRegion c N P :=
  convexHull_downlinkPowerUnion_mono fun P₁ P₂ hP₁ hP₂ hsum ↦
    uplinkInnerBoundOfBeamformers_subset_uplinkCapacityRegion c hP₁ hP₂ hc.σSq_pos
      (qIB P₁ P₂) (hqIB P₁ P₂ hP₁ hP₂ hsum)

/-- Multiple-pinch downlink capacity outer bound:
$\mathcal{C}_{\mathrm{M}}^{\mathrm{D}}
\subseteq \mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{D}}$. -/
theorem downlinkCapacityRegion_subset_multiPinchDownlinkOuterBound (c : WaveguideConfig)
    (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P : ℝ) :
    multiPinchDownlinkCapacityRegion c N P ⊆ multiPinchDownlinkOuterBound c N hc hne P :=
  convexHull_downlinkPowerUnion_mono fun _ _ hP₁ hP₂ _ ↦
    uplinkCapacityRegion_subset_uplinkOuterBound c N hc hne hP₁ hP₂

/-- Multiple-pinch downlink TDMA achievable rate region
$\mathcal{R}_{\mathrm{M},\mathrm{T}}^{\mathrm{D}} \triangleq
\mathrm{Conv}\left(\bigcup_{P_1 + P_2 = P} \mathcal{R}_{\mathrm{M},\mathrm{T}}^{\mathrm{U}}\right)$.
-/
def multiPinchDownlinkTDMARegion (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (downlinkPowerUnion P (multiPinchTDMARegion c N hc hne))

/-- Definitional unfolding of `multiPinchDownlinkTDMARegion`. -/
lemma multiPinchDownlinkTDMARegion_def (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P : ℝ) :
    multiPinchDownlinkTDMARegion c N hc hne P =
      convexHull ℝ (downlinkPowerUnion P (multiPinchTDMARegion c N hc hne)) := rfl

/-- Convexity of `multiPinchDownlinkTDMARegion`. -/
theorem convex_multiPinchDownlinkTDMARegion (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P : ℝ) :
    Convex ℝ (multiPinchDownlinkTDMARegion c N hc hne P) :=
  convex_convexHull ℝ _

/-- Whenever `0 ≤ P`, `(0, 0)` belongs to `multiPinchDownlinkTDMARegion c N hc hne P`. -/
theorem zero_mem_multiPinchDownlinkTDMARegion (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) {P : ℝ} (hP : 0 ≤ P) :
    (0, 0) ∈ multiPinchDownlinkTDMARegion c N hc hne P := by
  rw [multiPinchDownlinkTDMARegion_def]
  refine subset_convexHull ℝ _ ?_
  rw [mem_downlinkPowerUnion_iff]
  exact ⟨P / 2, P / 2, by linarith, by linarith, by ring,
    zero_mem_multiPinchTDMARegion c N hc hne (by linarith) (by linarith)⟩

/-- Multiple-pinch downlink FDMA achievable rate region
$\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{D}} \triangleq
\mathrm{Conv}\left(\bigcup_{P_1 + P_2 = P}
\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}}\right)$. -/
def multiPinchDownlinkFDMARegion (c : WaveguideConfig) (N : ℕ) (P : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (downlinkPowerUnion P (multiPinchFDMARegion c N))

/-- Definitional unfolding of `multiPinchDownlinkFDMARegion`. -/
lemma multiPinchDownlinkFDMARegion_def (c : WaveguideConfig) (N : ℕ) (P : ℝ) :
    multiPinchDownlinkFDMARegion c N P =
      convexHull ℝ (downlinkPowerUnion P (multiPinchFDMARegion c N)) := rfl

/-- Convexity of `multiPinchDownlinkFDMARegion`. -/
theorem convex_multiPinchDownlinkFDMARegion (c : WaveguideConfig) (N : ℕ) (P : ℝ) :
    Convex ℝ (multiPinchDownlinkFDMARegion c N P) :=
  convex_convexHull ℝ _

/-- Whenever the feasible beamformer set is nonempty, `(0, 0)` belongs to
`multiPinchDownlinkFDMARegion c N P` for `0 ≤ P` and `0 < c.σSq`. -/
theorem zero_mem_multiPinchDownlinkFDMARegion (c : WaveguideConfig) (N : ℕ)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P : ℝ} (hP : 0 ≤ P) (hσ : 0 < c.σSq) :
    (0, 0) ∈ multiPinchDownlinkFDMARegion c N P := by
  rw [multiPinchDownlinkFDMARegion_def]
  refine subset_convexHull ℝ _ ?_
  rw [mem_downlinkPowerUnion_iff]
  exact ⟨P / 2, P / 2, by linarith, by linarith, by ring,
    zero_mem_multiPinchFDMARegion c N hne (by linarith) (by linarith) hσ⟩

/-- At $N = 1$, `singlePinchDownlinkTDMARegion` coincides with `multiPinchDownlinkTDMARegion c 1`.
-/
theorem singlePinchDownlinkTDMARegion_eq_multiPinchDownlinkTDMARegion {c : WaveguideConfig}
    (hc : c.IsAdmissible) (hne : {q : Fin 1 → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P : ℝ) :
    singlePinchDownlinkTDMARegion c P = multiPinchDownlinkTDMARegion c 1 hc hne P := by
  rw [singlePinchDownlinkTDMARegion_def, multiPinchDownlinkTDMARegion_def]
  congr 1; ext r
  simp only [mem_downlinkPowerUnion_iff]
  refine exists_congr fun P₁ ↦ exists_congr fun P₂ ↦ and_congr_right fun hP₁ ↦
    and_congr_right fun hP₂ ↦ and_congr_right fun _ ↦ ?_
  rw [singlePinchTDMARegion_eq_multiPinchTDMARegion hc hne hP₁ hP₂]

/-- At $N = 1$, `singlePinchDownlinkFDMARegion` coincides with `multiPinchDownlinkFDMARegion c 1`.
-/
theorem singlePinchDownlinkFDMARegion_eq_multiPinchDownlinkFDMARegion {c : WaveguideConfig}
    (hc : c.IsAdmissible) (P : ℝ) :
    singlePinchDownlinkFDMARegion c P = multiPinchDownlinkFDMARegion c 1 P := by
  rw [singlePinchDownlinkFDMARegion_def, multiPinchDownlinkFDMARegion_def]
  congr 1; ext r
  simp only [mem_downlinkPowerUnion_iff]
  refine exists_congr fun P₁ ↦ exists_congr fun P₂ ↦ and_congr_right fun hP₁ ↦
    and_congr_right fun hP₂ ↦ and_congr_right fun _ ↦ ?_
  rw [singlePinchFDMARegion_eq_multiPinchFDMARegion hc hP₁ hP₂]

/-- Multiple-pinch downlink FDMA inner bound
$\mathcal{R}_{\mathrm{M},\mathrm{F},\mathrm{IB}}^{\mathrm{D}} \triangleq
\mathrm{Conv}\left(\bigcup_{P_1 + P_2 = P}
\mathcal{R}_{\mathrm{M},\mathrm{F},\mathrm{IB}}^{\mathrm{U}}\right)$. -/
def multiPinchDownlinkFDMAInnerBoundOfBeamformers (c : WaveguideConfig) {N : ℕ} (P : ℝ)
    (qF : ℝ → ℝ → ℝ → ℝ → (Fin N → ℝ)) : Set (ℝ × ℝ) :=
  convexHull ℝ
    (downlinkPowerUnion P (fun P₁ P₂ ↦ multiPinchFDMAInnerBoundOfBeamformers c P₁ P₂ (qF P₁ P₂)))

/-- Definitional unfolding of `multiPinchDownlinkFDMAInnerBoundOfBeamformers`. -/
lemma multiPinchDownlinkFDMAInnerBoundOfBeamformers_def (c : WaveguideConfig) {N : ℕ} (P : ℝ)
    (qF : ℝ → ℝ → ℝ → ℝ → (Fin N → ℝ)) :
    multiPinchDownlinkFDMAInnerBoundOfBeamformers c P qF =
      convexHull ℝ
        (downlinkPowerUnion P
          (fun P₁ P₂ ↦ multiPinchFDMAInnerBoundOfBeamformers c P₁ P₂ (qF P₁ P₂))) := rfl

/-- Convexity of `multiPinchDownlinkFDMAInnerBoundOfBeamformers`. -/
theorem convex_multiPinchDownlinkFDMAInnerBoundOfBeamformers (c : WaveguideConfig) {N : ℕ} (P : ℝ)
    (qF : ℝ → ℝ → ℝ → ℝ → (Fin N → ℝ)) :
    Convex ℝ (multiPinchDownlinkFDMAInnerBoundOfBeamformers c P qF) :=
  convex_convexHull ℝ _

/-- Multiple-pinch downlink FDMA inner bound inclusion:
$\mathcal{R}_{\mathrm{M},\mathrm{F},\mathrm{IB}}^{\mathrm{D}} \subseteq
\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{D}}$. -/
theorem multiPinchDownlinkFDMAInnerBound_subset_multiPinchDownlinkFDMARegion
    (c : WaveguideConfig) {N : ℕ} (P : ℝ) (qF : ℝ → ℝ → ℝ → ℝ → (Fin N → ℝ))
    (hqF : ∀ P₁ P₂ : ℝ, 0 ≤ P₁ → 0 ≤ P₂ → P₁ + P₂ = P →
      ∀ αF ∈ Set.Icc (0 : ℝ) 1, ∀ ρF ∈ Set.Icc (0 : ℝ) 1,
        IsFeasibleBeamformer c (qF P₁ P₂ αF ρF)) :
    multiPinchDownlinkFDMAInnerBoundOfBeamformers c P qF ⊆
      multiPinchDownlinkFDMARegion c N P :=
  convexHull_downlinkPowerUnion_mono fun P₁ P₂ hP₁ hP₂ hsum ↦
    multiPinchFDMAInnerBoundOfBeamformers_subset_multiPinchFDMARegion c P₁ P₂ (qF P₁ P₂)
      (hqF P₁ P₂ hP₁ hP₂ hsum)

/-- Multiple-pinch downlink FDMA region is nested in the multiple-pinch downlink capacity region:
$\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{D}}
\subseteq \mathcal{C}_{\mathrm{M}}^{\mathrm{D}}$. -/
theorem multiPinchDownlinkFDMARegion_subset_multiPinchDownlinkCapacityRegion
    (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible) (P : ℝ) :
    multiPinchDownlinkFDMARegion c N P ⊆ multiPinchDownlinkCapacityRegion c N P :=
  convexHull_downlinkPowerUnion_mono fun _ _ hP₁ hP₂ _ ↦
    multiPinchFDMARegion_subset_uplinkCapacityRegion c N hc hP₁ hP₂

/-- Multiple-pinch downlink FDMA outer bound:
$\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{D}}
\subseteq \mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{D}}$. -/
theorem multiPinchDownlinkFDMARegion_subset_multiPinchDownlinkOuterBound
    (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P : ℝ) :
    multiPinchDownlinkFDMARegion c N P ⊆ multiPinchDownlinkOuterBound c N hc hne P :=
  convexHull_downlinkPowerUnion_mono fun _ _ hP₁ hP₂ _ ↦
    (multiPinchFDMARegion_subset_uplinkCapacityRegion c N hc hP₁ hP₂).trans
      (uplinkCapacityRegion_subset_uplinkOuterBound c N hc hne hP₁ hP₂)

/-- Full multiple-pinch downlink inclusion chain:
$\mathcal{R}_{\mathrm{M},\mathrm{T}}^{\mathrm{D}} \subseteq
\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{D}} \subseteq
\mathcal{C}_{\mathrm{M}}^{\mathrm{D}}
\subseteq \mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{D}}$. -/
theorem multiPinchDownlink_region_inclusion_chain (c : WaveguideConfig) (N : ℕ)
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    (P : ℝ) :
    multiPinchDownlinkTDMARegion c N hc hne P ⊆ multiPinchDownlinkFDMARegion c N P ∧
      multiPinchDownlinkFDMARegion c N P ⊆ multiPinchDownlinkCapacityRegion c N P ∧
      multiPinchDownlinkCapacityRegion c N P ⊆ multiPinchDownlinkOuterBound c N hc hne P :=
  ⟨convexHull_downlinkPowerUnion_mono fun _ _ hP₁ hP₂ _ ↦
      multiPinchTDMARegion_subset_multiPinchFDMARegion c N hc hne hP₁ hP₂,
    multiPinchDownlinkFDMARegion_subset_multiPinchDownlinkCapacityRegion c N hc P,
    downlinkCapacityRegion_subset_multiPinchDownlinkOuterBound c N hc hne P⟩

/-- Diagonal uplink dominance: for $\sigma^2 > 0$, the downlink capacity region under total power
$P$ is contained in the symmetric dual uplink capacity region
$\mathcal{C}_{\mathrm{M}}^{\mathrm{U}}(P, P)$. -/
theorem downlinkCapacityRegion_subset_uplinkCapacityRegion_diag (c : WaveguideConfig)
    (N : ℕ) (hσ : 0 < c.σSq) (P : ℝ) :
    downlinkCapacityRegion c N P ⊆ uplinkCapacityRegion c N P P := by
  rw [downlinkCapacityRegion_eq_convexHull_powerUnion]
  refine convexHull_min ?_ (by rw [uplinkCapacityRegion_def]; exact convex_convexHull ℝ _)
  intro r hr
  rw [mem_downlinkPowerUnion_iff] at hr
  rcases hr with ⟨P₁, P₂, hP₁, hP₂, hsum, hrU⟩
  exact uplinkCapacityRegion_mono_power c N hP₁ hP₂ (by linarith) (by linarith) hσ hrU

/-- Quantitative closed-ball bound for the downlink capacity region: every rate pair in
`downlinkCapacityRegion c N P` lies in `Metric.closedBall 0 (asymptoticRateRadius c N P P)`. -/
theorem downlinkCapacityRegion_subset_closedBall_asymptoticRateRadius (c : WaveguideConfig)
    (N : ℕ) (hc : c.IsAdmissible) {P : ℝ} (hP : 0 ≤ P) :
    downlinkCapacityRegion c N P ⊆
      Metric.closedBall (0 : ℝ × ℝ) (asymptoticRateRadius c N P P) :=
  (downlinkCapacityRegion_subset_uplinkCapacityRegion_diag c N hc.σSq_pos P).trans
    (uplinkCapacityRegion_subset_closedBall_asymptoticRateRadius c N hc hP hP)

/-- Unbounded-aperture downlink capacity region $\mathcal{C}_{\mathrm{spacing}}^{\mathrm{D}}$ over
all spacing-feasible pinching beamformers $\mathbf{q} \in \mathcal{P}_{\mathrm{spacing}}(\Delta)$
(inhabited for every $N \in \mathbb{N}$ regardless of waveguide length). -/
def spacingDownlinkCapacityRegion (c : WaveguideConfig) (N : ℕ) (P : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (downlinkPowerUnion P (spacingUplinkCapacityRegion c N))

/-- Definitional unfolding of `spacingDownlinkCapacityRegion`. -/
lemma spacingDownlinkCapacityRegion_def (c : WaveguideConfig) (N : ℕ) (P : ℝ) :
    spacingDownlinkCapacityRegion c N P =
      convexHull ℝ (downlinkPowerUnion P (spacingUplinkCapacityRegion c N)) := rfl

/-- Convexity of `spacingDownlinkCapacityRegion`. -/
theorem convex_spacingDownlinkCapacityRegion (c : WaveguideConfig) (N : ℕ) (P : ℝ) :
    Convex ℝ (spacingDownlinkCapacityRegion c N P) :=
  convex_convexHull ℝ _

/-- For every $N \in \mathbb{N}$, `(0, 0)` belongs to `spacingDownlinkCapacityRegion c N P` when
`0 ≤ c.Δ`, `0 ≤ P`, and `0 < c.σSq`. -/
theorem zero_mem_spacingDownlinkCapacityRegion (c : WaveguideConfig) (N : ℕ)
    (hΔ : 0 ≤ c.Δ) {P : ℝ} (hP : 0 ≤ P) (hσ : 0 < c.σSq) :
    (0, 0) ∈ spacingDownlinkCapacityRegion c N P := by
  rw [spacingDownlinkCapacityRegion_def]
  refine subset_convexHull ℝ _ ?_
  rw [mem_downlinkPowerUnion_iff]
  exact ⟨P / 2, P / 2, by linarith, by linarith, by ring,
    zero_mem_spacingUplinkCapacityRegion c N hΔ (by linarith) (by linarith) hσ⟩

/-- Box-constrained `downlinkCapacityRegion` is contained in `spacingDownlinkCapacityRegion`. -/
theorem downlinkCapacityRegion_subset_spacingDownlinkCapacityRegion (c : WaveguideConfig)
    (N : ℕ) (P : ℝ) :
    downlinkCapacityRegion c N P ⊆ spacingDownlinkCapacityRegion c N P := by
  rw [downlinkCapacityRegion_eq_convexHull_powerUnion, spacingDownlinkCapacityRegion_def]
  exact convexHull_downlinkPowerUnion_mono fun P₁ P₂ _ _ _ ↦
    uplinkCapacityRegion_subset_spacingUplinkCapacityRegion c N P₁ P₂

/-- Unbounded-aperture multiple-pinch downlink FDMA region
$\mathcal{R}_{\mathrm{M},\mathrm{F},\mathrm{spacing}}^{\mathrm{D}}$ over all spacing-feasible
beamformers $\mathbf{q} \in \mathcal{P}_{\mathrm{spacing}}(\Delta)$. -/
def spacingMultiPinchDownlinkFDMARegion (c : WaveguideConfig) (N : ℕ) (P : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (downlinkPowerUnion P (spacingMultiPinchFDMARegion c N))

/-- Definitional unfolding of `spacingMultiPinchDownlinkFDMARegion`. -/
lemma spacingMultiPinchDownlinkFDMARegion_def (c : WaveguideConfig) (N : ℕ) (P : ℝ) :
    spacingMultiPinchDownlinkFDMARegion c N P =
      convexHull ℝ (downlinkPowerUnion P (spacingMultiPinchFDMARegion c N)) := rfl

/-- Convexity of `spacingMultiPinchDownlinkFDMARegion`. -/
theorem convex_spacingMultiPinchDownlinkFDMARegion (c : WaveguideConfig) (N : ℕ) (P : ℝ) :
    Convex ℝ (spacingMultiPinchDownlinkFDMARegion c N P) :=
  convex_convexHull ℝ _

/-- For every $N \in \mathbb{N}$, `(0, 0)` belongs to `spacingMultiPinchDownlinkFDMARegion c N P`
when `0 ≤ c.Δ`, `0 ≤ P`, and `0 < c.σSq`. -/
theorem zero_mem_spacingMultiPinchDownlinkFDMARegion (c : WaveguideConfig) (N : ℕ)
    (hΔ : 0 ≤ c.Δ) {P : ℝ} (hP : 0 ≤ P) (hσ : 0 < c.σSq) :
    (0, 0) ∈ spacingMultiPinchDownlinkFDMARegion c N P := by
  rw [spacingMultiPinchDownlinkFDMARegion_def]
  refine subset_convexHull ℝ _ ?_
  rw [mem_downlinkPowerUnion_iff]
  exact ⟨P / 2, P / 2, by linarith, by linarith, by ring,
    zero_mem_spacingMultiPinchFDMARegion c N hΔ (by linarith) (by linarith) hσ⟩

/-- Box-constrained `multiPinchDownlinkFDMARegion` is contained in
`spacingMultiPinchDownlinkFDMARegion`. -/
theorem multiPinchDownlinkFDMARegion_subset_spacingMultiPinchDownlinkFDMARegion
    (c : WaveguideConfig) (N : ℕ) (P : ℝ) :
    multiPinchDownlinkFDMARegion c N P ⊆ spacingMultiPinchDownlinkFDMARegion c N P :=
  convexHull_downlinkPowerUnion_mono fun P₁ P₂ _ _ _ ↦
    multiPinchFDMARegion_subset_spacingMultiPinchFDMARegion c N P₁ P₂

/-- Spacing-relaxed `spacingMultiPinchDownlinkFDMARegion` is contained in
`spacingDownlinkCapacityRegion`. -/
theorem spacingMultiPinchDownlinkFDMARegion_subset_spacingDownlinkCapacityRegion
    (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible) (P : ℝ) :
    spacingMultiPinchDownlinkFDMARegion c N P ⊆ spacingDownlinkCapacityRegion c N P :=
  convexHull_downlinkPowerUnion_mono fun _ _ hP₁ hP₂ _ ↦
    spacingMultiPinchFDMARegion_subset_spacingUplinkCapacityRegion c N hc hP₁ hP₂

private theorem spacingUplinkCapacityRegion_mono_power (c : WaveguideConfig) (N : ℕ)
    {p₁ p₂ P₁ P₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₁P₁ : p₁ ≤ P₁) (hp₂P₂ : p₂ ≤ P₂)
    (hσ : 0 < c.σSq) :
    spacingUplinkCapacityRegion c N p₁ p₂ ⊆ spacingUplinkCapacityRegion c N P₁ P₂ := by
  rw [spacingUplinkCapacityRegion_def, spacingUplinkCapacityRegion_def]
  apply convexHull_mono
  intro r hr
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hr ⊢
  rcases hr with ⟨q, hq, hrq⟩
  exact ⟨q, hq, uplinkSpecificCapacityRegion_mono_power c q hp₁ hp₂ hp₁P₁ hp₂P₂ hσ hrq⟩

/-- Diagonal uplink dominance for the spacing-relaxed downlink capacity region: for $\sigma^2 > 0$,
`spacingDownlinkCapacityRegion c N P` is contained in `spacingUplinkCapacityRegion c N P P`. -/
theorem spacingDownlinkCapacityRegion_subset_spacingUplinkCapacityRegion_diag
    (c : WaveguideConfig) (N : ℕ) (hσ : 0 < c.σSq) (P : ℝ) :
    spacingDownlinkCapacityRegion c N P ⊆ spacingUplinkCapacityRegion c N P P := by
  rw [spacingDownlinkCapacityRegion_def]
  refine convexHull_min ?_ (by rw [spacingUplinkCapacityRegion_def]; exact convex_convexHull ℝ _)
  intro r hr
  rw [mem_downlinkPowerUnion_iff] at hr
  rcases hr with ⟨P₁, P₂, hP₁, hP₂, hsum, hrU⟩
  exact spacingUplinkCapacityRegion_mono_power c N hP₁ hP₂ (by linarith) (by linarith) hσ hrU

/-- Quantitative closed-ball bound for `spacingDownlinkCapacityRegion c N P` for every
$N \in \mathbb{N}$. -/
theorem spacingDownlinkCapacityRegion_subset_closedBall_asymptoticRateRadius
    (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible) {P : ℝ} (hP : 0 ≤ P) :
    spacingDownlinkCapacityRegion c N P ⊆
      Metric.closedBall (0 : ℝ × ℝ) (asymptoticRateRadius c N P P) :=
  (spacingDownlinkCapacityRegion_subset_spacingUplinkCapacityRegion_diag c N hc.σSq_pos P).trans
    (spacingUplinkCapacityRegion_subset_closedBall_asymptoticRateRadius c N hc hP hP)

/-- Asymptotic collapse of the unbounded-aperture downlink capacity region
$\mathcal{C}_{\mathrm{spacing}}^{\mathrm{D}}$ as $N \to \infty$: any sequence
`r N ∈ spacingDownlinkCapacityRegion c N P` converges to `(0, 0)`. -/
theorem tendsto_zero_of_mem_spacingDownlinkCapacityRegion (c : WaveguideConfig)
    (hc : c.IsAdmissible) (hΔ : 0 < c.Δ) {P : ℝ} (hP : 0 ≤ P) (r : ℕ → ℝ × ℝ)
    (hr : ∀ᶠ N : ℕ in Filter.atTop, r N ∈ spacingDownlinkCapacityRegion c N P) :
    Filter.Tendsto r Filter.atTop (𝓝 (0, 0)) := by
  refine tendsto_zero_of_mem_spacingUplinkCapacityRegion c hc hΔ hP hP r ?_
  filter_upwards [hr] with N hrN
  exact spacingDownlinkCapacityRegion_subset_spacingUplinkCapacityRegion_diag c N hc.σSq_pos P hrN

/-- Asymptotic collapse of the spacing-relaxed multiple-pinch downlink FDMA region as
$N \to \infty$: any sequence `r N ∈ spacingMultiPinchDownlinkFDMARegion c N P` converges to
`(0, 0)`. -/
theorem tendsto_zero_of_mem_spacingMultiPinchDownlinkFDMARegion (c : WaveguideConfig)
    (hc : c.IsAdmissible) (hΔ : 0 < c.Δ) {P : ℝ} (hP : 0 ≤ P) (r : ℕ → ℝ × ℝ)
    (hr : ∀ᶠ N : ℕ in Filter.atTop, r N ∈ spacingMultiPinchDownlinkFDMARegion c N P) :
    Filter.Tendsto r Filter.atTop (𝓝 (0, 0)) := by
  refine tendsto_zero_of_mem_spacingDownlinkCapacityRegion c hc hΔ hP r ?_
  filter_upwards [hr] with N hrN
  exact spacingMultiPinchDownlinkFDMARegion_subset_spacingDownlinkCapacityRegion c N hc P hrN

/-- Asymptotic collapse of the downlink capacity region along an expanding waveguide sequence `c`:
any sequence `r N ∈ downlinkCapacityRegion (c N) N P` converges to `(0, 0)` as $N \to \infty$. -/
theorem tendsto_zero_of_mem_downlinkCapacityRegion (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 ≤ P) (r : ℕ → ℝ × ℝ)
    (hr : ∀ᶠ N : ℕ in Filter.atTop, r N ∈ downlinkCapacityRegion (c N) N P) :
    Filter.Tendsto r Filter.atTop (𝓝 (0, 0)) := by
  refine tendsto_zero_of_mem_uplinkCapacityRegion c₀ c hseq hc₀ hΔ hP hP r ?_
  filter_upwards [hr] with N hrN
  exact downlinkCapacityRegion_subset_uplinkCapacityRegion_diag (c N) N (hseq.1 N).σSq_pos P hrN

/-- Asymptotic collapse of the multiple-pinch downlink FDMA region along an expanding waveguide
sequence `c`: any sequence `r N ∈ multiPinchDownlinkFDMARegion (c N) N P` converges to `(0, 0)`
as $N \to \infty$. -/
theorem tendsto_zero_of_mem_multiPinchDownlinkFDMARegion (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 ≤ P) (r : ℕ → ℝ × ℝ)
    (hr : ∀ᶠ N : ℕ in Filter.atTop, r N ∈ multiPinchDownlinkFDMARegion (c N) N P) :
    Filter.Tendsto r Filter.atTop (𝓝 (0, 0)) := by
  refine tendsto_zero_of_mem_downlinkCapacityRegion c₀ c hseq hc₀ hΔ hP r ?_
  filter_upwards [hr] with N hrN
  rw [← multiPinchDownlinkCapacityRegion_eq_downlinkCapacityRegion]
  exact multiPinchDownlinkFDMARegion_subset_multiPinchDownlinkCapacityRegion (c N) N
    (hseq.1 N) P hrN

/-- Asymptotic collapse of the multiple-pinch downlink TDMA region along an expanding waveguide
sequence `c`: any sequence
`r N ∈ multiPinchDownlinkTDMARegion (c N) N (hseq.1 N) (hseq.2.2 N) P` converges to `(0, 0)` as
$N \to \infty$. -/
theorem tendsto_zero_of_mem_multiPinchDownlinkTDMARegion (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 ≤ P) (r : ℕ → ℝ × ℝ)
    (hr : ∀ᶠ N : ℕ in Filter.atTop,
      r N ∈ multiPinchDownlinkTDMARegion (c N) N (hseq.1 N) (hseq.2.2 N) P) :
    Filter.Tendsto r Filter.atTop (𝓝 (0, 0)) := by
  refine tendsto_zero_of_mem_downlinkCapacityRegion c₀ c hseq hc₀ hΔ hP r ?_
  filter_upwards [hr] with N hrN
  rw [← multiPinchDownlinkCapacityRegion_eq_downlinkCapacityRegion]
  exact (multiPinchDownlink_region_inclusion_chain (c N) N (hseq.1 N) (hseq.2.2 N) P).2.1
    ((multiPinchDownlink_region_inclusion_chain (c N) N (hseq.1 N) (hseq.2.2 N) P).1 hrN)

/-! ### Joint intended-domain non-vacuity for asymptotic and spacing-relaxed regions -/

private lemma mem_convexHull_downlinkPowerUnion {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    {F : ℝ → ℝ → Set (ℝ × ℝ)} {r : ℝ × ℝ} (hr : r ∈ F P₁ P₂) :
    r ∈ convexHull ℝ (downlinkPowerUnion (P₁ + P₂) F) :=
  subset_convexHull ℝ _
    ((mem_downlinkPowerUnion_iff (P₁ + P₂) F r).mpr ⟨P₁, P₂, hP₁, hP₂, rfl, hr⟩)

/-- Admissibility of `expandingWaveguideSeq c₀ N` for every $N \in \mathbb{N}$ when
`hc₀ : c₀.IsAdmissible`. -/
theorem isAdmissible_expandingWaveguideSeq {c₀ : WaveguideConfig} (hc₀ : c₀.IsAdmissible)
    (N : ℕ) : (expandingWaveguideSeq c₀ N).IsAdmissible :=
  (isExpandingWaveguideSeq_expandingWaveguideSeq hc₀).1 N

/-- Nonemptiness of the feasible beamformer set for `expandingWaveguideSeq c₀ N` for every
$N \in \mathbb{N}$ when `hc₀ : c₀.IsAdmissible`. -/
theorem nonempty_isFeasibleBeamformer_expandingWaveguideSeq {c₀ : WaveguideConfig}
    (hc₀ : c₀.IsAdmissible) (N : ℕ) :
    {q : Fin N → ℝ | IsFeasibleBeamformer (expandingWaveguideSeq c₀ N) q}.Nonempty :=
  (isExpandingWaveguideSeq_expandingWaveguideSeq hc₀).2.2 N

/-- Along `expandingWaveguideSeq c₀` with `0 ≤ c₀.k₀`, `0 < P₁`, and `0 < P₂`, for every
$N \ge 1$ there exists a strictly positive rate pair `(r₁, r₂)` belonging simultaneously to the
expanding-waveguide TDMA, FDMA, capacity, and outer-bound regions (uplink at `(P₁, P₂)` and
downlink at `P₁ + P₂`) and to the fixed-`c₀` spacing-relaxed FDMA and capacity regions. -/
theorem exists_pos_rate_mem_expanding_and_spacing (c₀ : WaveguideConfig)
    (hc₀ : c₀.IsAdmissible) (hk₀ : 0 ≤ c₀.k₀) {N : ℕ} (hN : 1 ≤ N)
    {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    ∃ r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      r ∈ multiPinchTDMARegion (expandingWaveguideSeq c₀ N) N
        (isAdmissible_expandingWaveguideSeq hc₀ N)
        (nonempty_isFeasibleBeamformer_expandingWaveguideSeq hc₀ N) P₁ P₂ ∧
      r ∈ multiPinchFDMARegion (expandingWaveguideSeq c₀ N) N P₁ P₂ ∧
      r ∈ uplinkCapacityRegion (expandingWaveguideSeq c₀ N) N P₁ P₂ ∧
      r ∈ uplinkOuterBound (expandingWaveguideSeq c₀ N) N
        (isAdmissible_expandingWaveguideSeq hc₀ N)
        (nonempty_isFeasibleBeamformer_expandingWaveguideSeq hc₀ N) P₁ P₂ ∧
      r ∈ multiPinchDownlinkTDMARegion (expandingWaveguideSeq c₀ N) N
        (isAdmissible_expandingWaveguideSeq hc₀ N)
        (nonempty_isFeasibleBeamformer_expandingWaveguideSeq hc₀ N) (P₁ + P₂) ∧
      r ∈ multiPinchDownlinkFDMARegion (expandingWaveguideSeq c₀ N) N (P₁ + P₂) ∧
      r ∈ downlinkCapacityRegion (expandingWaveguideSeq c₀ N) N (P₁ + P₂) ∧
      r ∈ multiPinchDownlinkOuterBound (expandingWaveguideSeq c₀ N) N
        (isAdmissible_expandingWaveguideSeq hc₀ N)
        (nonempty_isFeasibleBeamformer_expandingWaveguideSeq hc₀ N) (P₁ + P₂) ∧
      r ∈ spacingMultiPinchFDMARegion c₀ N P₁ P₂ ∧
      r ∈ spacingUplinkCapacityRegion c₀ N P₁ P₂ ∧
      r ∈ spacingMultiPinchDownlinkFDMARegion c₀ N (P₁ + P₂) ∧
      r ∈ spacingDownlinkCapacityRegion c₀ N (P₁ + P₂) := by
  set cN := expandingWaveguideSeq c₀ N
  have hcN := isAdmissible_expandingWaveguideSeq hc₀ N
  have hneN := nonempty_isFeasibleBeamformer_expandingWaveguideSeq hc₀ N
  obtain ⟨q₁, hq₁_feas, hq₁_sp, hq₁_pos⟩ :=
    exists_feasibleBeamformer_normSq_effectiveChannel_pos c₀ hc₀ hk₀ hN 0
  obtain ⟨q₂, hq₂_feas, hq₂_sp, hq₂_pos⟩ :=
    exists_feasibleBeamformer_normSq_effectiveChannel_pos c₀ hc₀ hk₀ hN 1
  have hch₁ : 0 < ‖effectiveChannel c₀ q₁ 0‖ ^ 2 := hq₁_pos
  have hch₂ : 0 < ‖effectiveChannel c₀ q₂ 1‖ ^ 2 := hq₂_pos
  have hrate₁_pos : 0 < perUserRate c₀ P₁ q₁ 0 := by
    rw [perUserRate_def]
    have hsnr : 0 < P₁ * ‖effectiveChannel c₀ q₁ 0‖ ^ 2 / c₀.σSq :=
      div_pos (mul_pos hP₁ hch₁) hc₀.σSq_pos
    exact Real.logb_pos (by norm_num) (by linarith)
  have hrate₂_pos : 0 < perUserRate c₀ P₂ q₂ 1 := by
    rw [perUserRate_def]
    have hsnr : 0 < P₂ * ‖effectiveChannel c₀ q₂ 1‖ ^ 2 / c₀.σSq :=
      div_pos (mul_pos hP₂ hch₂) hc₀.σSq_pos
    exact Real.logb_pos (by norm_num) (by linarith)
  set r₁ : ℝ := (1 / 2) * perUserRate c₀ P₁ q₁ 0
  set r₂ : ℝ := (1 / 2) * perUserRate c₀ P₂ q₂ 1
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₂_pos : 0 < r₂ := by positivity
  have hr_tdma_q : (r₁, r₂) ∈
      tdmaRegionOfEndpointRates (perUserRate c₀ P₁ q₁ 0) (perUserRate c₀ P₂ q₂ 1) := by
    rw [mem_tdmaRegionOfEndpointRates_iff]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hr₁_pos.le, le_rfl, hr₂_pos.le,
      by dsimp only [r₂]; linarith⟩
  have hmax₁ : perUserRate c₀ P₁ q₁ 0 ≤
      perUserRate cN P₁ (maxGainBeamformer cN hcN hneN 0) 0 :=
    perUserRate_le_maxGainBeamformer cN hcN hneN hP₁.le 0 hq₁_feas
  have hmax₂ : perUserRate c₀ P₂ q₂ 1 ≤
      perUserRate cN P₂ (maxGainBeamformer cN hcN hneN 1) 1 :=
    perUserRate_le_maxGainBeamformer cN hcN hneN hP₂.le 1 hq₂_feas
  have hr_tdma : (r₁, r₂) ∈ multiPinchTDMARegion cN N hcN hneN P₁ P₂ := by
    rw [multiPinchTDMARegion_def, mem_tdmaRegionOfEndpointRates_iff]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hr₁_pos.le, ?_, hr₂_pos.le, ?_⟩
    · exact mul_le_mul_of_nonneg_left hmax₁ (by norm_num)
    · have hhalf : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [hhalf]
      exact mul_le_mul_of_nonneg_left hmax₂ (by norm_num)
  have hchain := multiPinch_region_inclusion_chain cN N hcN hneN hP₁.le hP₂.le
  have hr_fdma : (r₁, r₂) ∈ multiPinchFDMARegion cN N P₁ P₂ := hchain.1 hr_tdma
  have hr_cap : (r₁, r₂) ∈ uplinkCapacityRegion cN N P₁ P₂ := hchain.2.1 hr_fdma
  have hr_out : (r₁, r₂) ∈ uplinkOuterBound cN N hcN hneN P₁ P₂ := hchain.2.2 hr_cap
  have hr_sp_fdma : (r₁, r₂) ∈ spacingMultiPinchFDMARegion c₀ N P₁ P₂ :=
    tdmaRegionOfEndpointRates_subset_convexHull_fdma c₀ hP₁.le hP₂.le hc₀.σSq_pos
      {q : Fin N → ℝ | IsSpacingFeasible c₀.Δ q} hq₁_sp hq₂_sp hr_tdma_q
  have hr_sp_cap : (r₁, r₂) ∈ spacingUplinkCapacityRegion c₀ N P₁ P₂ :=
    spacingMultiPinchFDMARegion_subset_spacingUplinkCapacityRegion c₀ N hc₀ hP₁.le hP₂.le
      hr_sp_fdma
  refine ⟨(r₁, r₂), hr₁_pos, hr₂_pos, hr_tdma, hr_fdma, hr_cap, hr_out, ?_, ?_, ?_, ?_,
    hr_sp_fdma, hr_sp_cap, ?_, ?_⟩
  · exact mem_convexHull_downlinkPowerUnion hP₁.le hP₂.le hr_tdma
  · exact mem_convexHull_downlinkPowerUnion hP₁.le hP₂.le hr_fdma
  · rw [downlinkCapacityRegion_eq_convexHull_powerUnion]
    exact mem_convexHull_downlinkPowerUnion hP₁.le hP₂.le hr_cap
  · exact mem_convexHull_downlinkPowerUnion hP₁.le hP₂.le hr_out
  · exact mem_convexHull_downlinkPowerUnion hP₁.le hP₂.le hr_sp_fdma
  · exact mem_convexHull_downlinkPowerUnion hP₁.le hP₂.le hr_sp_cap

/-- For every $N \ge 1$ and positive powers `0 < P₁`, `0 < P₂`, `multiPinchTDMARegion` along
`expandingWaveguideSeq c₀` contains a strictly positive rate pair `(r₁, r₂)` when
`hc₀ : c₀.IsAdmissible` and `0 ≤ c₀.k₀`. -/
theorem exists_pos_rate_mem_multiPinchTDMARegion_expanding (c₀ : WaveguideConfig)
    (hc₀ : c₀.IsAdmissible) (hk₀ : 0 ≤ c₀.k₀) {N : ℕ} (hN : 1 ≤ N)
    {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    ∃ r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      r ∈ multiPinchTDMARegion (expandingWaveguideSeq c₀ N) N
        (isAdmissible_expandingWaveguideSeq hc₀ N)
        (nonempty_isFeasibleBeamformer_expandingWaveguideSeq hc₀ N) P₁ P₂ := by
  obtain ⟨r, hr1, hr2, hr_tdma, _⟩ :=
    exists_pos_rate_mem_expanding_and_spacing c₀ hc₀ hk₀ hN hP₁ hP₂
  exact ⟨r, hr1, hr2, hr_tdma⟩

/-- For every $N \ge 1$ and positive total power `0 < P`, `multiPinchDownlinkTDMARegion` along
`expandingWaveguideSeq c₀` contains a strictly positive rate pair `(r₁, r₂)` when
`hc₀ : c₀.IsAdmissible` and `0 ≤ c₀.k₀`. -/
theorem exists_pos_rate_mem_multiPinchDownlinkTDMARegion_expanding (c₀ : WaveguideConfig)
    (hc₀ : c₀.IsAdmissible) (hk₀ : 0 ≤ c₀.k₀) {N : ℕ} (hN : 1 ≤ N) {P : ℝ} (hP : 0 < P) :
    ∃ r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      r ∈ multiPinchDownlinkTDMARegion (expandingWaveguideSeq c₀ N) N
        (isAdmissible_expandingWaveguideSeq hc₀ N)
        (nonempty_isFeasibleBeamformer_expandingWaveguideSeq hc₀ N) P := by
  obtain ⟨r, hr1, hr2, _, _, _, _, hr_dl_tdma, _⟩ :=
    exists_pos_rate_mem_expanding_and_spacing c₀ hc₀ hk₀ hN (half_pos hP) (half_pos hP)
  have hsum : P / 2 + P / 2 = P := add_halves P
  rw [hsum] at hr_dl_tdma
  exact ⟨r, hr1, hr2, hr_dl_tdma⟩

/-- Joint intended-domain non-vacuity witness on the benchmark configuration `benchConfig` for the
asymptotic $N \to \infty$ theorems:
1. For every $N \in \mathbb{N}$, `(0, 0)` belongs to all six expanding-waveguide region sequences
   along `expandingWaveguideSeq benchConfig` and to all four spacing-relaxed region sequences on
   `benchConfig`.
2. For every $N \ge 1$, a strictly positive rate pair `(r₁, r₂)` (`0 < r₁ ∧ 0 < r₂`) belongs
   simultaneously to all six expanding-waveguide region sequences (plus `uplinkOuterBound` and
   `multiPinchDownlinkOuterBound`) and to all four fixed-`benchConfig` spacing-relaxed region
   sequences. -/
theorem asymptotic_benchConfig_nonvacuous :
    (∀ N : ℕ,
      (0, 0) ∈ uplinkCapacityRegion (expandingWaveguideSeq benchConfig N) N
        (1 / 100) (1 / 100) ∧
      (0, 0) ∈ multiPinchFDMARegion (expandingWaveguideSeq benchConfig N) N
        (1 / 100) (1 / 100) ∧
      (0, 0) ∈ multiPinchTDMARegion (expandingWaveguideSeq benchConfig N) N
        (isAdmissible_expandingWaveguideSeq benchConfig_isAdmissible N)
        (nonempty_isFeasibleBeamformer_expandingWaveguideSeq benchConfig_isAdmissible N)
        (1 / 100) (1 / 100) ∧
      (0, 0) ∈ downlinkCapacityRegion (expandingWaveguideSeq benchConfig N) N (2 / 100) ∧
      (0, 0) ∈ multiPinchDownlinkFDMARegion (expandingWaveguideSeq benchConfig N) N (2 / 100) ∧
      (0, 0) ∈ multiPinchDownlinkTDMARegion (expandingWaveguideSeq benchConfig N) N
        (isAdmissible_expandingWaveguideSeq benchConfig_isAdmissible N)
        (nonempty_isFeasibleBeamformer_expandingWaveguideSeq benchConfig_isAdmissible N)
        (2 / 100) ∧
      (0, 0) ∈ spacingUplinkCapacityRegion benchConfig N (1 / 100) (1 / 100) ∧
      (0, 0) ∈ spacingMultiPinchFDMARegion benchConfig N (1 / 100) (1 / 100) ∧
      (0, 0) ∈ spacingDownlinkCapacityRegion benchConfig N (2 / 100) ∧
      (0, 0) ∈ spacingMultiPinchDownlinkFDMARegion benchConfig N (2 / 100)) ∧
    (∀ N : ℕ, 1 ≤ N → ∃ r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      r ∈ multiPinchTDMARegion (expandingWaveguideSeq benchConfig N) N
        (isAdmissible_expandingWaveguideSeq benchConfig_isAdmissible N)
        (nonempty_isFeasibleBeamformer_expandingWaveguideSeq benchConfig_isAdmissible N)
        (1 / 100) (1 / 100) ∧
      r ∈ multiPinchFDMARegion (expandingWaveguideSeq benchConfig N) N (1 / 100) (1 / 100) ∧
      r ∈ uplinkCapacityRegion (expandingWaveguideSeq benchConfig N) N (1 / 100) (1 / 100) ∧
      r ∈ uplinkOuterBound (expandingWaveguideSeq benchConfig N) N
        (isAdmissible_expandingWaveguideSeq benchConfig_isAdmissible N)
        (nonempty_isFeasibleBeamformer_expandingWaveguideSeq benchConfig_isAdmissible N)
        (1 / 100) (1 / 100) ∧
      r ∈ multiPinchDownlinkTDMARegion (expandingWaveguideSeq benchConfig N) N
        (isAdmissible_expandingWaveguideSeq benchConfig_isAdmissible N)
        (nonempty_isFeasibleBeamformer_expandingWaveguideSeq benchConfig_isAdmissible N)
        (2 / 100) ∧
      r ∈ multiPinchDownlinkFDMARegion (expandingWaveguideSeq benchConfig N) N (2 / 100) ∧
      r ∈ downlinkCapacityRegion (expandingWaveguideSeq benchConfig N) N (2 / 100) ∧
      r ∈ multiPinchDownlinkOuterBound (expandingWaveguideSeq benchConfig N) N
        (isAdmissible_expandingWaveguideSeq benchConfig_isAdmissible N)
        (nonempty_isFeasibleBeamformer_expandingWaveguideSeq benchConfig_isAdmissible N)
        (2 / 100) ∧
      r ∈ spacingMultiPinchFDMARegion benchConfig N (1 / 100) (1 / 100) ∧
      r ∈ spacingUplinkCapacityRegion benchConfig N (1 / 100) (1 / 100) ∧
      r ∈ spacingMultiPinchDownlinkFDMARegion benchConfig N (2 / 100) ∧
      r ∈ spacingDownlinkCapacityRegion benchConfig N (2 / 100)) := by
  have hc₀ := benchConfig_isAdmissible
  have hk₀ : 0 ≤ benchConfig.k₀ := div_nonneg (by positivity) (by norm_num)
  have hseq := isExpandingWaveguideSeq_expandingWaveguideSeq hc₀
  have hP₁ : (0 : ℝ) < 1 / 100 := by norm_num
  have hP₂ : (0 : ℝ) < 1 / 100 := by norm_num
  have hP : (0 : ℝ) ≤ 2 / 100 := by norm_num
  have hsum : (1 / 100 : ℝ) + 1 / 100 = 2 / 100 := by norm_num
  refine ⟨fun N ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun N hN ↦ ?_⟩
  · exact zero_mem_uplinkCapacityRegion_of_isExpandingWaveguideSeq hseq N hP₁.le hP₂.le
  · exact zero_mem_multiPinchFDMARegion _ N (hseq.2.2 N) hP₁.le hP₂.le (hseq.1 N).σSq_pos
  · exact zero_mem_multiPinchTDMARegion _ N (hseq.1 N) (hseq.2.2 N) hP₁.le hP₂.le
  · exact zero_mem_downlinkCapacityRegion _ N (hseq.2.2 N) hP (hseq.1 N).σSq_pos
  · exact zero_mem_multiPinchDownlinkFDMARegion _ N (hseq.2.2 N) hP (hseq.1 N).σSq_pos
  · exact zero_mem_multiPinchDownlinkTDMARegion _ N (hseq.1 N) (hseq.2.2 N) hP
  · exact zero_mem_spacingUplinkCapacityRegion benchConfig N hc₀.Δ_nonneg hP₁.le hP₂.le
      hc₀.σSq_pos
  · exact zero_mem_spacingMultiPinchFDMARegion benchConfig N hc₀.Δ_nonneg hP₁.le hP₂.le
      hc₀.σSq_pos
  · exact zero_mem_spacingDownlinkCapacityRegion benchConfig N hc₀.Δ_nonneg hP hc₀.σSq_pos
  · exact zero_mem_spacingMultiPinchDownlinkFDMARegion benchConfig N hc₀.Δ_nonneg hP hc₀.σSq_pos
  · obtain ⟨r, hr1, hr2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      exists_pos_rate_mem_expanding_and_spacing benchConfig hc₀ hk₀ hN hP₁ hP₂
    rw [hsum] at h5 h6 h7 h8 h11 h12
    exact ⟨r, hr1, hr2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end Papers.arxiv_2506_14298

end
