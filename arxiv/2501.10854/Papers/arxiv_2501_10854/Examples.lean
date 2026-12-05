module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Mohammad NaseriTehrani, MohammadJavad Salehi, and Antti Tölli,
   "Achievable DoF Bounds for Cache-Aided Asymmetric MIMO Communications",
   arXiv:2501.10854 (v3, 2026-03-11), https://arxiv.org/abs/2501.10854.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_10854.LinearDecodability
public import Papers.arxiv_2501_10854.ScheduleRealizations
public import Papers.arxiv_2501_10854.Schemes
public import Papers.arxiv_2501_10854.SystemModel

/-!
# Worked Transmission Designs and Numerical Separations

Formalization of Appendix B (Example 1, `Examples_Tx_Design.tex`, Eqs. (29)–(37)) and the exact
rational DoF separations of Section IV (`SimulationResults.tex`, Tables Ia–Ic and Table II) in
`arXiv:2501.10854v3`:

1. **Symmetric DoF Characterization (`symMimoMaxDoF_eq_of_mem_of_bound`)**: Evaluates
   `symMimoMaxDoF K L G t` at arbitrary user counts without brute-force search by combining
   feasible-pair membership with the interference bound `(Ω - t - 1) * β < L`.
2. **Appendix B, Example 1 (`example1Network`, `K = 10, L = 4, γ = 1 / 5, G_1 = 2, G_2 = 4`)**:
   - **min-G**: `(Ω*, β*) = (4, 2)` (`DoF = 8, ϑ = 45, φ = 14, S = 630`), packet-index sets on
     `{0, 1, 2, 5}` (Eq. (29)), and explicit `{-1, 0, 1}` zero-forcing realization of Eq. (30).
   - **Grouping**: Per-group optima `(3, 2)` and `(2, 4)` (`DoF = 48 / 7 < 8`), verification of
     Eq. (13) (`4 = K_{(1)} (1 - γ) F ≠ K_{(1)} F = 5`), Group 1 packet-index subset-size note and
     `t_j = 1` singleton evaluation for Eqs. (31) and (33) (see `README.md#formalization-notes`),
     and explicit `{-1, 0, 1}` zero-forcing realizations of Eqs. (32) and (34).
   - **Phantom**: Parameters `(Ghat, Ωhat, βhat) = (4, 3, 4)` (`Z = 1440, Z_MC = 1080, Z_UC = 360,
     S_MC = 120, S_UC = 90`, `DoF = 48 / 7`), end-to-end `phantomSchedule` DoF on `example1Network`,
     singleton multicast packet-index sets on `{0, 1, 5}` (Eq. (35)) alongside the 4-user `(4, 3)`
     variant on `{0, 1, 2, 5}` (`DoF = 8`, Eqs. (35)–(36)), and explicit `{-1, 0, 1}` zero-forcing
     realization of the 4-stream unicast vector on `{0, 1}` without cache cancellation (Eq. (37),
     `example1_phantom_uc_tx_realization`).
3. **Section IV Numerical Separations (Tables Ia–Ic and Table II)**:
   - Table Ia (`K = 100, L = 12, Kg = ![25, 75], γ = 0.04`): `20 < 224 / 11 < 672 / 31`.
   - Tables Ib–Ic (`Kg = ![50, 50]` and `![75, 25]`): `160 / 9 < 20` and `192 / 11 < 20`.
   - Table II (`K = 500, L = 12`): `112 < 72800 / 447 < 63600 / 353` at `γ = 0.1`, `20 < 22` at
     `γ = 0.01`.

## Source correspondence

- Appendix B (`Examples_Tx_Design.tex`, Example 1, Eqs. (29)–(37), `arXiv:2501.10854v3`) and
  Section IV (`SimulationResults.tex`, Tables Ia–Ic and Table II, `arXiv:2501.10854v3`).
-/

namespace Papers.arxiv_2501_10854

open scoped Matrix

@[expose] public section

/-! ### Section 1: Characterization of Optimal Symmetric MIMO-CC DoF -/

/-- Exact characterization of `symMimoMaxDoF`: if `(Ωstar, βstar)` belongs to
`symMimoFeasiblePairs K L G t` and dominates `Ω * β` for every feasible pair `(Ω, β)` with
`Ω ≤ K`, then `symMimoMaxDoF K L G t = Ωstar * βstar`. -/
theorem symMimoMaxDoF_eq_of_mem_of_bound {K L G t Ωstar βstar : ℕ}
    (hmem : (Ωstar, βstar) ∈ symMimoFeasiblePairs K L G t)
    (hbound : ∀ Ω β, SymMimoFeasible L G t Ω β → Ω ≤ K → Ω * β ≤ Ωstar * βstar) :
    symMimoMaxDoF K L G t = Ωstar * βstar := by
  refine le_antisymm ?_ (le_symMimoMaxDoF_of_mem hmem)
  rw [symMimoMaxDoF_def]
  refine Finset.sup_le fun p hp ↦ ?_
  rcases p with ⟨Ω, β⟩
  rw [mem_symMimoFeasiblePairs_iff] at hp
  exact hbound Ω β hp.2 hp.1

private lemma mem_symMimoFeasiblePairs_of_slack {K L G t Ω β : ℕ}
    (hΩK : Ω ≤ K) (htΩ : t + 1 ≤ Ω) (hβ1 : 1 ≤ β) (hβG : β ≤ G)
    (hres : (Ω - t - 1) * β + β ≤ L) :
    (Ω, β) ∈ symMimoFeasiblePairs K L G t := by
  rw [mem_symMimoFeasiblePairs_iff, symMimoFeasible_iff_phantomBound]
  have hC : 1 ≤ Nat.choose (Ω - 1) t := Nat.choose_pos (by omega)
  refine ⟨hΩK, htΩ, hβ1, hβG, by omega, ?_⟩
  calc
    β = β * 1 := (mul_one β).symm
    _ ≤ (L - (Ω - t - 1) * β) * 1 := Nat.mul_le_mul_right 1 (by omega)
    _ ≤ (L - (Ω - t - 1) * β) * Nat.choose (Ω - 1) t := Nat.mul_le_mul_left _ hC

private lemma symMimoMaxDoF_rx2_of_eq {K L t Ωstar : ℕ}
    (ht : 1 ≤ t) (htΩ : t + 1 ≤ Ωstar) (hΩK : Ωstar ≤ K) (hL : (Ωstar - t) * 2 = L) :
    symMimoMaxDoF K L 2 t = Ωstar * 2 := by
  have hmem : (Ωstar, 2) ∈ symMimoFeasiblePairs K L 2 t :=
    mem_symMimoFeasiblePairs_of_slack hΩK htΩ (by omega) (by omega) (by omega)
  refine symMimoMaxDoF_eq_of_mem_of_bound hmem fun Ω β hf _ ↦ ?_
  have hlt := symMimoFeasible_mul_lt_tx hf
  rw [symMimoFeasible_def] at hf
  rcases hf with ⟨_, hβ1, hβG, _⟩
  interval_cases β <;> omega

private lemma symMimoMaxDoF_tx12_rx4 {K t : ℕ} (ht : 1 ≤ t) (hK : t + 3 ≤ K) :
    symMimoMaxDoF K 12 4 t = (t + 3) * 4 := by
  have hmem : (t + 3, 4) ∈ symMimoFeasiblePairs K 12 4 t :=
    mem_symMimoFeasiblePairs_of_slack hK (by omega) (by omega) (by omega) (by omega)
  refine symMimoMaxDoF_eq_of_mem_of_bound hmem fun Ω β hf _ ↦ ?_
  have hlt := symMimoFeasible_mul_lt_tx hf
  rw [symMimoFeasible_def] at hf
  rcases hf with ⟨_, hβ1, hβG, _⟩
  interval_cases β <;> omega

private lemma rectU_conjTranspose_mul_rectH {Gk m L : ℕ} (hm : m ≤ Gk)
    (R : Matrix (Fin m) (Fin L) ℂ) :
    (Matrix.of fun (r : Fin Gk) (j : Fin m) ↦ if r.1 = j.1 then (1 : ℂ) else 0)ᴴ *
        (Matrix.of fun (r : Fin Gk) (c : Fin L) ↦
          if hr : r.1 < m then R ⟨r.1, hr⟩ c else 0) = R := by
  ext i c
  rw [Matrix.mul_apply]
  let r₀ : Fin Gk := ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  rw [Finset.sum_eq_single r₀]
  · simp [r₀, i.2]
  · intro r _ hr
    have hne : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ r₀) hnot

/-! ### Section 2: Appendix B, Example 1 (Eqs. (29)–(37)) -/

/-- Benchmark asymmetric MIMO network with `K = 10` users split into two 5-user groups having
`G_k = 2` (`k < 5`) and `G_k = 4` (`k ≥ 5`), `L = 4` transmit antennas, `N = 5` files, cache
capacity `M = 1` (`γ = 1 / 5`), and unit normalized file size `F = 1`. -/
def example1Network : AsymMimoNetwork where
  numUsers := 10
  numTxAntennas := 4
  numRxAntennas k := if k.1 < 5 then 2 else 4
  numFiles := 5
  cacheFiles := 1
  fileSize := 1

/-- Definition lemma for `example1Network`. -/
theorem example1Network_def :
    example1Network =
      { numUsers := 10
        numTxAntennas := 4
        numRxAntennas := fun k ↦ if k.1 < 5 then 2 else 4
        numFiles := 5
        cacheFiles := 1
        fileSize := 1 } := rfl

private lemma example1Network_rx_eq (k : Fin 10) :
    example1Network.numRxAntennas k = if k.1 < 5 then 2 else 4 := rfl

/-- Derived system parameters of `example1Network`: cache ratio `γ = 1 / 5`, coded-caching gain
`K * γ = 2`, and minimum receive antenna count `Gcheck = 2`. -/
theorem example1Network_params :
    example1Network.cacheRatio = 1 / 5 ∧
      example1Network.realCcGain = 2 ∧
      minRxAntennas example1Network.numRxAntennas = 2 := by
  have hcr : example1Network.cacheRatio = 1 / 5 := by
    rw [AsymMimoNetwork.cacheRatio_def, example1Network_def]; norm_num
  have hcc : example1Network.realCcGain = 2 := by
    rw [AsymMimoNetwork.realCcGain_def, hcr, example1Network_def]; norm_num
  refine ⟨hcr, hcc, le_antisymm ?_ ?_⟩
  · have hle := minRxAntennas_le example1Network.numRxAntennas (0 : Fin 10)
    rw [example1Network_rx_eq] at hle
    exact le_trans hle (by decide)
  · obtain ⟨k, hk⟩ := exists_eq_minRxAntennas (by decide) example1Network.numRxAntennas
    rw [← hk]; change 2 ≤ if k.1 < 5 then 2 else 4; split_ifs <;> omega

/-- Parameter verification for the min-G scheme on `example1Network`: `(Ω*, β*) = (4, 2)` achieves
`symMimoMaxDoF 10 4 2 2 = 8`, `minGOptimalDoF example1Network 2 = 8`, `ϑcheck = 45`,
`φcheck = 14`, and `Scheck = 630`. -/
theorem example1_minG_params :
    symMimoMaxDoF 10 4 2 2 = 8 ∧
      (4, 2) ∈ symMimoFeasiblePairs 10 4 2 2 ∧
      minGOptimalDoF example1Network 2 = 8 ∧
      minGSubfileCount 10 2 = 45 ∧
      minGSubpacketFactor 10 2 4 2 = 14 ∧
      minGTransmissionCount 10 2 4 = 630 := by
  have hmem : (4, 2) ∈ symMimoFeasiblePairs 10 4 2 2 :=
    mem_symMimoFeasiblePairs_of_slack (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmax : symMimoMaxDoF 10 4 2 2 = 8 :=
    symMimoMaxDoF_rx2_of_eq (Ωstar := 4) (by omega) (by omega) (by omega) (by omega)
  have hopt : minGOptimalDoF example1Network 2 = 8 := by
    rw [minGOptimalDoF_def, example1Network_params.2.2]
    change (symMimoMaxDoF 10 4 2 2 : ℝ) = 8
    rw [hmax]; norm_num
  refine ⟨hmax, hmem, hopt, ?_, ?_, ?_⟩
  · rw [minGSubfileCount_def]; decide
  · rw [minGSubpacketFactor_def]; decide
  · rw [minGTransmissionCount_def]; decide

/-- Explicit 2-element packet-index families `packetIndexSet K_s 2 k` for the 4-user min-G target
subset `K_s = {0, 1, 2, 5}` on `example1Network`. -/
theorem example1_minG_packetIndexSets :
    let K_s : Finset (Fin 10) := {0, 1, 2, 5}
    packetIndexSet K_s 2 0 = {{1, 2}, {1, 5}, {2, 5}} ∧
      packetIndexSet K_s 2 1 = {{0, 2}, {0, 5}, {2, 5}} ∧
      packetIndexSet K_s 2 2 = {{0, 1}, {0, 5}, {1, 5}} ∧
      packetIndexSet K_s 2 5 = {{0, 1}, {0, 2}, {1, 2}} := by
  dsimp only; simp only [packetIndexSet_def]; decide

/-- Constructive `{-1, 0, 1}`-valued channel, combiner, and transmit beamformer realization of the
8-subpacket min-G multicast transmission on `K_s = {0, 1, 2, 5}`, proving nullspace membership,
unit effective MIMO channels, and exact noiseless linear recovery. -/
theorem example1_minG_tx_realization :
    let G : Fin 10 → ℕ := example1Network.numRxAntennas
    let K_s : Finset (Fin 10) := {0, 1, 2, 5}
    let P : Fin 10 → Fin 2 → Finset (Fin 10) := fun k ↦
      if k = 0 then ![{1, 2}, {1, 5}]
      else if k = 1 then ![{0, 2}, {0, 5}]
      else if k = 2 then ![{0, 1}, {0, 5}]
      else if k = 5 then ![{0, 1}, {1, 2}]
      else fun _ ↦ ∅
    ∃ (H : ∀ k, Matrix (Fin (G k)) (Fin 4) ℂ)
      (U : ∀ k, Matrix (Fin (G k)) (Fin 2) ℂ)
      (w : Fin 10 → Fin 2 → Fin 4 → ℂ),
      (∀ k r c, H k r c ∈ ({-1, 0, 1} : Set ℂ)) ∧
        (∀ k r j, U k r j ∈ ({-1, 0, 1} : Set ℂ)) ∧
        (∀ k j c, w k j c ∈ ({-1, 0, 1} : Set ℂ)) ∧
        (∀ k ∈ K_s, ∀ j,
          P k j ∈ packetIndexSet K_s 2 k ∧
            w k j ∈ beamformerNullspace K_s (P k j) k H U) ∧
        (∀ k ∈ K_s, effectiveMimoChannel (H k) (U k) (w k) = 1) ∧
        (∀ (sym : Fin 10 → Fin 2 → ℂ) (k : Fin 10), k ∈ K_s →
          (effectiveMimoChannel (H k) (U k) (w k))⁻¹ *ᵥ
            ((U k)ᴴ *ᵥ
              (userRxSignal (H k) (phantomTxSignal K_s (fun _ ↦ 2) sym w) 0 -
                userCachedInterference K_s P k (H k) sym w)) = sym k) := by
  intro G K_s P
  let R : Fin 10 → Matrix (Fin 2) (Fin 4) ℂ := fun k ↦
    if k = 0 then Matrix.of ![![1, 0, 1, 0], ![0, 1, 0, 1]]
    else if k = 1 then Matrix.of ![![0, 1, 1, 0], ![1, 0, 0, 1]]
    else if k = 2 then Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1]]
    else Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]
  let H : ∀ k, Matrix (Fin (G k)) (Fin 4) ℂ := fun k ↦
    Matrix.of fun r c ↦ if hr : r.1 < 2 then R k ⟨r.1, hr⟩ c else 0
  let U : ∀ k, Matrix (Fin (G k)) (Fin 2) ℂ := fun _ ↦
    Matrix.of fun r j ↦ if r.1 = j.1 then 1 else 0
  let w : Fin 10 → Fin 2 → Fin 4 → ℂ := fun k ↦
    if k = 0 then ![![0, 0, 1, 0], ![0, 1, 0, 0]]
    else if k = 1 then ![![0, 0, 1, 0], ![1, 0, 0, 0]]
    else if k = 2 then ![![0, 0, 1, 0], ![-1, 0, 0, 1]]
    else if k = 5 then ![![1, 0, 0, 0], ![0, 1, 0, -1]]
    else 0
  have hG2 : ∀ k : Fin 10, 2 ≤ G k := fun k ↦ by
    dsimp only [G]; rw [example1Network_rx_eq]; split_ifs <;> omega
  have hUH : ∀ k : Fin 10, (U k)ᴴ * H k = R k := fun k ↦
    rectU_conjTranspose_mul_rectH (hG2 k) (R k)
  have hR_mem : ∀ k (r2 : Fin 2) c, R k r2 c ∈ ({-1, 0, 1} : Set ℂ) := by
    intro k r2 c; dsimp only [R]; split_ifs <;> fin_cases r2 <;> fin_cases c <;> simp
  have hH_mem : ∀ k r c, H k r c ∈ ({-1, 0, 1} : Set ℂ) := by
    intro k r c; dsimp only [H, Matrix.of_apply]
    split_ifs with hr
    · exact hR_mem k ⟨r.1, hr⟩ c
    · simp
  have hU_mem : ∀ k r j, U k r j ∈ ({-1, 0, 1} : Set ℂ) := by
    intro k r j; dsimp only [U, Matrix.of_apply]; split_ifs <;> simp
  have hw_mem : ∀ k j c, w k j c ∈ ({-1, 0, 1} : Set ℂ) := by
    intro k j c; dsimp only [w]; split_ifs <;> fin_cases j <;> fin_cases c <;> simp
  have hnull : ∀ k ∈ K_s, ∀ j,
      P k j ∈ packetIndexSet K_s 2 k ∧ w k j ∈ beamformerNullspace K_s (P k j) k H U := by
    intro k hk j
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 5 := by dsimp only [K_s] at hk; simpa using hk
    have hP : P k j ∈ packetIndexSet K_s 2 k := by
      rcases hk_cases with rfl | rfl | rfl | rfl <;> fin_cases j <;>
        (dsimp only [P, K_s]; rw [packetIndexSet_def]; decide)
    refine ⟨hP, ?_⟩
    rw [mem_beamformerNullspace_iff]
    intro k' hk'
    rw [Matrix.mulVec_mulVec, hUH k']
    rw [interferingUsers_def] at hk'
    rcases hk_cases with rfl | rfl | rfl | rfl <;> fin_cases j <;>
      (dsimp [K_s, P] at hk'; fin_cases k' <;> simp at hk';
       ext i; fin_cases i <;> simp [R, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
  have heff : ∀ k ∈ K_s, effectiveMimoChannel (H k) (U k) (w k) = 1 := by
    intro k hk
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 5 := by dsimp only [K_s] at hk; simpa using hk
    rw [effectiveMimoChannel_def, hUH k]
    rcases hk_cases with rfl | rfl | rfl | rfl <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [R, w, Matrix.mul_apply, Fin.sum_univ_four])
  refine ⟨H, U, w, hH_mem, hU_mem, hw_mem, hnull, heff, ?_⟩
  intro sym k hk
  have hunit : IsUnit ((U k)ᴴ * H k * txBeamformerMatrix (w k)) := by
    rw [← effectiveMimoChannel_def, heff k hk]; exact isUnit_one
  rw [effectiveMimoChannel_def]
  exact phantom_linear_decodability_noiseless K_s P k H U sym w hk
    (fun k'' hk'' j ↦ (hnull k'' hk'' j).2) hunit

/-- Parameter verification for the Grouping scheme on `example1Network`: `(Ω*_{(1)}, β*_{(1)}) =
(3, 2)` (`DoF = 6`) and `(Ω*_{(2)}, β*_{(2)}) = (2, 4)` (`DoF = 8`), yielding `ϑ = 5`, `φ_1 = 6`,
`φ_2 = 4`, `S_1 = 20`, `S_2 = 10`, and `groupingOptimalDoF = 48 / 7 < 8 = minGOptimalDoF`. -/
theorem example1_grouping_params :
    symMimoMaxDoF 5 4 2 1 = 6 ∧
      (3, 2) ∈ symMimoFeasiblePairs 5 4 2 1 ∧
      symMimoMaxDoF 5 4 4 1 = 8 ∧
      (2, 4) ∈ symMimoFeasiblePairs 5 4 4 1 ∧
      groupSubfileCount 5 1 = 5 ∧
      groupSubpacketFactor 5 1 3 2 = 6 ∧
      groupSubpacketFactor 5 1 2 4 = 4 ∧
      groupTransmissionCount 5 1 3 = 20 ∧
      groupTransmissionCount 5 1 2 = 10 ∧
      groupingOptimalDoF 2 4 ![2, 4] ![5, 5] ![1, 1] = 48 / 7 ∧
      groupingOptimalDoF 2 4 ![2, 4] ![5, 5] ![1, 1] < minGOptimalDoF example1Network 2 := by
  have hmem1 : (3, 2) ∈ symMimoFeasiblePairs 5 4 2 1 :=
    mem_symMimoFeasiblePairs_of_slack (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmax1 : symMimoMaxDoF 5 4 2 1 = 6 :=
    symMimoMaxDoF_rx2_of_eq (Ωstar := 3) (by omega) (by omega) (by omega) (by omega)
  have hmem2 : (2, 4) ∈ symMimoFeasiblePairs 5 4 4 1 :=
    mem_symMimoFeasiblePairs_of_slack (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmax2 : symMimoMaxDoF 5 4 4 1 = 8 := by
    refine (symMimoMaxDoF_eq_of_mem_of_bound hmem2 fun Ω β hf hΩK ↦ ?_).trans (by norm_num)
    have hlt := symMimoFeasible_mul_lt_tx hf
    rw [symMimoFeasible_def] at hf
    rcases hf with ⟨htΩ, hβ1, hβG, hmain⟩
    interval_cases β
    · omega
    · omega
    · have hΩ3 : Ω ≤ 3 := by omega
      interval_cases Ω
      · omega
      · exfalso; revert hmain; decide
    · omega
  have hdof : groupingOptimalDoF 2 4 ![2, 4] ![5, 5] ![1, 1] = 48 / 7 := by
    rw [groupingOptimalDoF_def, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hmax1, hmax2]; norm_num
  have hlt_minG :
      groupingOptimalDoF 2 4 ![2, 4] ![5, 5] ![1, 1] < minGOptimalDoF example1Network 2 := by
    rw [hdof, example1_minG_params.2.2.1]; norm_num
  refine ⟨hmax1, hmem1, hmax2, hmem2, ?_, ?_, ?_, ?_, ?_, hdof, hlt_minG⟩
  · rw [groupSubfileCount_def]; decide
  · rw [groupSubpacketFactor_def]; decide
  · rw [groupSubpacketFactor_def]; decide
  · rw [groupTransmissionCount_def]; decide
  · rw [groupTransmissionCount_def]; decide

/-- Counterexample on the first 5-user group of `example1Network` (`Kj = 5, M = 1, N = 5, tj = 1,
Ωj = 3, βj = 2, F = 1`): total delivered data in interval 1 equals `4 = Kj * (1 - γ) * F`, which
is strictly smaller than the unscaled product `Kj * F = 5`. -/
theorem example1_grouping_unscaled_bits_counterexample :
    example1Network.cacheFiles = 1 ∧
      example1Network.numFiles = 5 ∧
      example1Network.fileSize = 1 ∧
      ((groupTransmissionCount 5 1 3 : ℝ) * 3 * 2) *
          (1 / ((groupSubfileCount 5 1 * groupSubpacketFactor 5 1 3 2 : ℕ) : ℝ)) = 4 ∧
      ((groupTransmissionCount 5 1 3 : ℝ) * 3 * 2) *
          (1 / ((groupSubfileCount 5 1 * groupSubpacketFactor 5 1 3 2 : ℕ) : ℝ)) ≠
        (5 : ℝ) * 1 := by
  rcases example1_grouping_params with ⟨_, _, _, _, hϑ, hφ1, _, hS1, _⟩
  have hval :
      ((groupTransmissionCount 5 1 3 : ℝ) * 3 * 2) *
          (1 / ((groupSubfileCount 5 1 * groupSubpacketFactor 5 1 3 2 : ℕ) : ℝ)) = 4 := by
    rw [hS1, hϑ, hφ1]; norm_num
  refine ⟨rfl, rfl, rfl, hval, ?_⟩
  rw [hval]; norm_num

/-- Subset-size witness and `t_j = 1` singleton packet-index evaluation for Grouping on
`example1Network`: requiring `|P| = 2` on `K_{s1} = {0, 1, 2}` yields cardinality `1 ≠ 2`, whereas
setting `|P| = t_1 = 1` yields `{{1}, {2}}`, `{{0}, {2}}`, `{{0}, {1}}` on `{0, 1, 2}` and `{{6}}`,
`{{5}}` on `{5, 6}`. -/
theorem example1_grouping_pktIdx_discrepancy_and_repair :
    let K_s1 : Finset (Fin 10) := {0, 1, 2}
    let K_s2 : Finset (Fin 10) := {5, 6}
    (packetIndexSet K_s1 2 0).card = 1 ∧
      (packetIndexSet K_s1 2 0).card ≠ 2 ∧
      packetIndexSet K_s1 1 0 = {{1}, {2}} ∧
      packetIndexSet K_s1 1 1 = {{0}, {2}} ∧
      packetIndexSet K_s1 1 2 = {{0}, {1}} ∧
      packetIndexSet K_s2 1 5 = {{6}} ∧
      packetIndexSet K_s2 1 6 = {{5}} := by
  dsimp only; simp only [packetIndexSet_def]; decide

/-- Explicit `{-1, 0, 1}`-valued zero-forcing realizations for both Grouping user groups on
`example1Network`: a 6-stream multicast vector on `{0, 1, 2}` and an 8-stream multicast vector on
`{5, 6}`, each achieving `effectiveMimoChannel = 1` and noiseless linear recovery. -/
theorem example1_grouping_tx_realizations :
    let G : Fin 10 → ℕ := example1Network.numRxAntennas
    let K_s1 : Finset (Fin 10) := {0, 1, 2}
    let P₁ : Fin 10 → Fin 2 → Finset (Fin 10) := fun k ↦
      if k = 0 then ![{1}, {2}]
      else if k = 1 then ![{0}, {2}]
      else if k = 2 then ![{0}, {1}]
      else fun _ ↦ ∅
    let K_s2 : Finset (Fin 10) := {5, 6}
    let P₂ : Fin 10 → Fin 4 → Finset (Fin 10) := fun k ↦
      if k = 5 then fun _ ↦ {6}
      else if k = 6 then fun _ ↦ {5}
      else fun _ ↦ ∅
    (∃ (H₁ : ∀ k, Matrix (Fin (G k)) (Fin 4) ℂ)
        (U₁ : ∀ k, Matrix (Fin (G k)) (Fin 2) ℂ)
        (w₁ : Fin 10 → Fin 2 → Fin 4 → ℂ),
        (∀ k r c, H₁ k r c ∈ ({-1, 0, 1} : Set ℂ)) ∧
          (∀ k r j, U₁ k r j ∈ ({-1, 0, 1} : Set ℂ)) ∧
          (∀ k j c, w₁ k j c ∈ ({-1, 0, 1} : Set ℂ)) ∧
          (∀ k ∈ K_s1, ∀ j,
            P₁ k j ∈ packetIndexSet K_s1 1 k ∧
              w₁ k j ∈ beamformerNullspace K_s1 (P₁ k j) k H₁ U₁) ∧
          (∀ k ∈ K_s1, effectiveMimoChannel (H₁ k) (U₁ k) (w₁ k) = 1) ∧
          (∀ (sym : Fin 10 → Fin 2 → ℂ) (k : Fin 10), k ∈ K_s1 →
            (effectiveMimoChannel (H₁ k) (U₁ k) (w₁ k))⁻¹ *ᵥ
              ((U₁ k)ᴴ *ᵥ
                (userRxSignal (H₁ k) (phantomTxSignal K_s1 (fun _ ↦ 2) sym w₁) 0 -
                  userCachedInterference K_s1 P₁ k (H₁ k) sym w₁)) = sym k)) ∧
      (∃ (H₂ : ∀ k, Matrix (Fin (G k)) (Fin 4) ℂ)
        (U₂ : ∀ k, Matrix (Fin (G k)) (Fin 4) ℂ)
        (w₂ : Fin 10 → Fin 4 → Fin 4 → ℂ),
        (∀ k r c, H₂ k r c ∈ ({-1, 0, 1} : Set ℂ)) ∧
          (∀ k r j, U₂ k r j ∈ ({-1, 0, 1} : Set ℂ)) ∧
          (∀ k j c, w₂ k j c ∈ ({-1, 0, 1} : Set ℂ)) ∧
          (∀ k ∈ K_s2, ∀ j,
            P₂ k j ∈ packetIndexSet K_s2 1 k ∧
              w₂ k j ∈ beamformerNullspace K_s2 (P₂ k j) k H₂ U₂) ∧
          (∀ k ∈ K_s2, effectiveMimoChannel (H₂ k) (U₂ k) (w₂ k) = 1) ∧
          (∀ (sym : Fin 10 → Fin 4 → ℂ) (k : Fin 10), k ∈ K_s2 →
            (effectiveMimoChannel (H₂ k) (U₂ k) (w₂ k))⁻¹ *ᵥ
              ((U₂ k)ᴴ *ᵥ
                (userRxSignal (H₂ k) (phantomTxSignal K_s2 (fun _ ↦ 4) sym w₂) 0 -
                  userCachedInterference K_s2 P₂ k (H₂ k) sym w₂)) = sym k)) := by
  intro G K_s1 P₁ K_s2 P₂
  have hG2 : ∀ k : Fin 10, 2 ≤ G k := fun k ↦ by
    dsimp only [G]; rw [example1Network_rx_eq]; split_ifs <;> omega
  constructor
  · let R₁ : Fin 10 → Matrix (Fin 2) (Fin 4) ℂ := fun k ↦
      if k = 0 then Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]
      else if k = 1 then Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1]]
      else Matrix.of ![![1, 0, 1, 0], ![0, 1, 0, 1]]
    let H₁ : ∀ k, Matrix (Fin (G k)) (Fin 4) ℂ := fun k ↦
      Matrix.of fun r c ↦ if hr : r.1 < 2 then R₁ k ⟨r.1, hr⟩ c else 0
    let U₁ : ∀ k, Matrix (Fin (G k)) (Fin 2) ℂ := fun _ ↦
      Matrix.of fun r j ↦ if r.1 = j.1 then 1 else 0
    let w₁ : Fin 10 → Fin 2 → Fin 4 → ℂ := fun k ↦
      if k = 0 then ![![1, 0, -1, 0], ![0, 1, 0, 0]]
      else if k = 1 then ![![-1, 0, 1, 0], ![0, 0, 0, 1]]
      else if k = 2 then ![![1, 0, 0, 0], ![0, 0, 0, 1]]
      else 0
    have hUH₁ : ∀ k : Fin 10, (U₁ k)ᴴ * H₁ k = R₁ k := fun k ↦
      rectU_conjTranspose_mul_rectH (hG2 k) (R₁ k)
    have hR₁_mem : ∀ k (r2 : Fin 2) c, R₁ k r2 c ∈ ({-1, 0, 1} : Set ℂ) := by
      intro k r2 c; dsimp only [R₁]; split_ifs <;> fin_cases r2 <;> fin_cases c <;> simp
    have hH₁_mem : ∀ k r c, H₁ k r c ∈ ({-1, 0, 1} : Set ℂ) := by
      intro k r c; dsimp only [H₁, Matrix.of_apply]
      split_ifs with hr
      · exact hR₁_mem k ⟨r.1, hr⟩ c
      · simp
    have hU₁_mem : ∀ k r j, U₁ k r j ∈ ({-1, 0, 1} : Set ℂ) := by
      intro k r j; dsimp only [U₁, Matrix.of_apply]; split_ifs <;> simp
    have hw₁_mem : ∀ k j c, w₁ k j c ∈ ({-1, 0, 1} : Set ℂ) := by
      intro k j c; dsimp only [w₁]; split_ifs <;> fin_cases j <;> fin_cases c <;> simp
    have hnull₁ : ∀ k ∈ K_s1, ∀ j,
        P₁ k j ∈ packetIndexSet K_s1 1 k ∧ w₁ k j ∈ beamformerNullspace K_s1 (P₁ k j) k H₁ U₁ := by
      intro k hk j
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by dsimp only [K_s1] at hk; simpa using hk
      have hP : P₁ k j ∈ packetIndexSet K_s1 1 k := by
        rcases hk_cases with rfl | rfl | rfl <;> fin_cases j <;>
          (dsimp only [P₁, K_s1]; rw [packetIndexSet_def]; decide)
      refine ⟨hP, ?_⟩
      rw [mem_beamformerNullspace_iff]
      intro k' hk'
      rw [Matrix.mulVec_mulVec, hUH₁ k']
      rw [interferingUsers_def] at hk'
      rcases hk_cases with rfl | rfl | rfl <;> fin_cases j <;>
        (dsimp [K_s1, P₁] at hk'; fin_cases k' <;> simp at hk';
         ext i; fin_cases i <;> simp [R₁, w₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
    have heff₁ : ∀ k ∈ K_s1, effectiveMimoChannel (H₁ k) (U₁ k) (w₁ k) = 1 := by
      intro k hk
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by dsimp only [K_s1] at hk; simpa using hk
      rw [effectiveMimoChannel_def, hUH₁ k]
      rcases hk_cases with rfl | rfl | rfl <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [R₁, w₁, Matrix.mul_apply, Fin.sum_univ_four])
    refine ⟨H₁, U₁, w₁, hH₁_mem, hU₁_mem, hw₁_mem, hnull₁, heff₁, ?_⟩
    intro sym k hk
    have hunit : IsUnit ((U₁ k)ᴴ * H₁ k * txBeamformerMatrix (w₁ k)) := by
      rw [← effectiveMimoChannel_def, heff₁ k hk]; exact isUnit_one
    rw [effectiveMimoChannel_def]
    exact phantom_linear_decodability_noiseless K_s1 P₁ k H₁ U₁ sym w₁ hk
      (fun k'' hk'' j ↦ (hnull₁ k'' hk'' j).2) hunit
  · let H₂ : ∀ k, Matrix (Fin (G k)) (Fin 4) ℂ := fun _ ↦
      Matrix.of fun r c ↦ if hr : r.1 < 4 then (1 : Matrix (Fin 4) (Fin 4) ℂ) ⟨r.1, hr⟩ c else 0
    let U₂ : ∀ k, Matrix (Fin (G k)) (Fin 4) ℂ := fun _ ↦
      Matrix.of fun r j ↦ if r.1 = j.1 then 1 else 0
    let w₂ : Fin 10 → Fin 4 → Fin 4 → ℂ := fun _ j c ↦ if j = c then 1 else 0
    have hH₂_mem : ∀ k r c, H₂ k r c ∈ ({-1, 0, 1} : Set ℂ) := by
      intro k r c; dsimp only [H₂, Matrix.of_apply]
      split_ifs with hr
      · rw [Matrix.one_apply]; split_ifs <;> simp
      · simp
    have hU₂_mem : ∀ k r j, U₂ k r j ∈ ({-1, 0, 1} : Set ℂ) := by
      intro k r j; dsimp only [U₂, Matrix.of_apply]; split_ifs <;> simp
    have hw₂_mem : ∀ k j c, w₂ k j c ∈ ({-1, 0, 1} : Set ℂ) := by
      intro k j c; dsimp only [w₂]; split_ifs <;> simp
    have hnull₂ : ∀ k ∈ K_s2, ∀ j,
        P₂ k j ∈ packetIndexSet K_s2 1 k ∧ w₂ k j ∈ beamformerNullspace K_s2 (P₂ k j) k H₂ U₂ := by
      intro k hk j
      have hk_cases : k = 5 ∨ k = 6 := by dsimp only [K_s2] at hk; simpa using hk
      have hP : P₂ k j ∈ packetIndexSet K_s2 1 k := by
        rcases hk_cases with rfl | rfl
        · change ({6} : Finset (Fin 10)) ∈ packetIndexSet K_s2 1 5
          rw [packetIndexSet_def]; decide
        · change ({5} : Finset (Fin 10)) ∈ packetIndexSet K_s2 1 6
          rw [packetIndexSet_def]; decide
      refine ⟨hP, ?_⟩
      rw [mem_beamformerNullspace_iff]
      intro k' hk'
      rw [interferingUsers_def] at hk'
      rcases hk_cases with rfl | rfl <;>
        (dsimp [K_s2, P₂] at hk'; fin_cases k' <;> simp at hk')
    have heff₂ : ∀ k ∈ K_s2, effectiveMimoChannel (H₂ k) (U₂ k) (w₂ k) = 1 := by
      intro k hk
      have hk_cases : k = 5 ∨ k = 6 := by dsimp only [K_s2] at hk; simpa using hk
      have hG4 : 4 ≤ G k := by
        rcases hk_cases with rfl | rfl <;> (dsimp only [G]; rw [example1Network_rx_eq]; decide)
      have hUH₂ : (U₂ k)ᴴ * H₂ k = 1 :=
        rectU_conjTranspose_mul_rectH hG4 (1 : Matrix (Fin 4) (Fin 4) ℂ)
      rw [effectiveMimoChannel_def, hUH₂, Matrix.one_mul]
      ext i j; simp [txBeamformerMatrix_apply, w₂, Matrix.one_apply, eq_comm]
    refine ⟨H₂, U₂, w₂, hH₂_mem, hU₂_mem, hw₂_mem, hnull₂, heff₂, ?_⟩
    intro sym k hk
    have hunit : IsUnit ((U₂ k)ᴴ * H₂ k * txBeamformerMatrix (w₂ k)) := by
      rw [← effectiveMimoChannel_def, heff₂ k hk]; exact isUnit_one
    rw [effectiveMimoChannel_def]
    exact phantom_linear_decodability_noiseless K_s2 P₂ k H₂ U₂ sym w₂ hk
      (fun k'' hk'' j ↦ (hnull₂ k'' hk'' j).2) hunit

/-- Parameter and schedule DoF verification for the Phantom scheme on `example1Network`: with
`Ghat = 4, Ωhat = 3, βhat = 4, t = 2`, verifies `PhantomFeasible 4 4 2 3 4`, `ϑhat = 45`,
`φhat = 4`, `S_MC = 120`, `Z = 1440`, `Z_MC = 1080`, `Z_UC = 360`, `90 * 4 = 360`,
`phantomDoF = 48 / 7`, and end-to-end `(phantomSchedule ...).dofOfRate = 48 / 7` via
`canonicalUserPartition ![5, 5]` and `balancedUnicastUsers` (`d = r = 2`). -/
theorem example1_phantom_params :
    let Gg : Fin 2 → ℕ := ![2, 4]
    let Kg : Fin 2 → ℕ := ![5, 5]
    let βg : Fin 2 → ℕ := fun j ↦ phantomStreams 4 (Gg j)
    let U : Fin 2 → Finset (Fin example1Network.numUsers) := fun j ↦
      (canonicalUserPartition Kg j).map (finCongr (by decide)).toEmbedding
    let ucUsers := balancedUnicastUsers (U 0) 2 90
    let ucStreams := balancedUnicastStreams example1Network.numUsers 2 90
    let f₀ := minGSubpacketSize example1Network.fileSize example1Network.numUsers 2 3 4
    PhantomFeasible 4 4 2 3 4 ∧
      minGSubfileCount 10 2 = 45 ∧
      minGSubpacketFactor 10 2 3 4 = 4 ∧
      minGTransmissionCount 10 2 3 = 120 ∧
      phantomTotalMissing 10 2 3 4 = 1440 ∧
      phantomMcPackets 10 2 3 Kg βg = 1080 ∧
      phantomUcPackets 10 2 3 4 4 Gg Kg βg = 360 ∧
      90 * 4 = 360 ∧
      phantomDoF 10 4 3 4 4 Gg Kg βg = 48 / 7 ∧
      (phantomSchedule example1Network.numUsers 2 3 4 90 example1Network.numRxAntennas
          ucUsers ucStreams f₀).dofOfRate = 48 / 7 := by
  intro Gg Kg βg U ucUsers ucStreams f₀
  have hfeas : PhantomFeasible 4 4 2 3 4 := by rw [phantomFeasible_def]; decide
  have hZMC : phantomMcPackets 10 2 3 Kg βg = 1080 := by
    rw [phantomMcPackets_def, Fin.sum_univ_two]; dsimp only [Kg, βg, Gg]
    simp only [phantomStreams_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    decide
  have hZUC : phantomUcPackets 10 2 3 4 4 Gg Kg βg = 360 := by
    rw [phantomUcPackets_def, Finset.sum_filter, Fin.sum_univ_two]; dsimp only [Kg, βg, Gg]
    simp only [phantomStreams_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    decide
  have hdof : phantomDoF 10 4 3 4 4 Gg Kg βg = 48 / 7 := by
    rw [phantomDoF_def, Finset.sum_filter, Fin.sum_univ_two]; dsimp only [Kg, βg, Gg]
    simp only [phantomStreams_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hcard : ∀ j : Fin 2, (U j).card = Kg j := fun j ↦ by
    dsimp only [U]; rw [Finset.card_map, canonicalUserPartition_card]
  have hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (U j₁) (U j₂) := by
    intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro k hk₁ hk₂
    simp only [U, Finset.mem_map_equiv] at hk₁ hk₂
    exact Finset.disjoint_left.mp (canonicalUserPartition_pairwise_disjoint Kg hne) hk₁ hk₂
  have hcov : (Finset.univ : Finset (Fin 2)).biUnion U = Finset.univ := by
    ext k
    simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      finCongr_symm, mem_canonicalUserPartition_iff, iff_true]
    exact ⟨_, rfl⟩
  have hG_part : ∀ j : Fin 2, ∀ k ∈ U j, example1Network.numRxAntennas k = Gg j := by
    intro j k hk
    rcases Finset.mem_map.mp hk with ⟨x, hx, rfl⟩
    rw [canonicalUserPartition_def] at hx
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    fin_cases j <;> fin_cases i <;> decide
  have hd : 2 ≤ (U 0).card := by rw [hcard 0]; decide
  have hrG : ∀ k ∈ U 0, 2 ≤ example1Network.numRxAntennas k := fun k hk ↦ by
    rw [hG_part 0 k hk]; decide
  have hUC : ∀ s_uc : Fin 90, ∑ k ∈ ucUsers s_uc, ucStreams s_uc k = 4 := fun s_uc ↦
    (balancedUnicast_sum_streams (U 0) example1Network.numRxAntennas 2 2 4 90
      hd (by norm_num) hrG s_uc).2
  have hf₀ : f₀ ≠ 0 :=
    minGSubpacketSize_ne_zero (by rw [example1Network_def]; norm_num)
      (by omega) (by decide) (by omega)
  have hsched_dof :
      (phantomSchedule example1Network.numUsers 2 3 4 90 example1Network.numRxAntennas
          ucUsers ucStreams f₀).dofOfRate = 48 / 7 := by
    have hSUC : 90 * 4 = phantomUcPackets example1Network.numUsers 2 3 4 4 Gg Kg
        (fun j ↦ phantomStreams 4 (Gg j)) := by
      change 90 * 4 = phantomUcPackets 10 2 3 4 4 Gg Kg βg
      rw [hZUC]
    have heq := phantomSchedule_dof example1Network.numUsers 4 2 3 4 4 90
      example1Network.numRxAntennas U Gg Kg ucUsers ucStreams f₀ hf₀ (by omega) (by omega)
      (by decide) (by omega) (by decide) hdisj hcov hcard hG_part hUC hSUC
    exact heq.trans hdof
  refine ⟨hfeas, ?_, ?_, ?_, ?_, hZMC, hZUC, by norm_num, hdof, hsched_dof⟩
  · rw [minGSubfileCount_def]; decide
  · rw [minGSubpacketFactor_def]; decide
  · rw [minGTransmissionCount_def]; decide
  · rw [phantomTotalMissing_def]; decide

/-- Subset-size witness and dual parameter evaluations for Phantom multicast packet-index families
on `example1Network`: on `K_mc3 = {0, 1, 5}`, `packetIndexSet K_mc3 2 0` has size `1` and omits
`{1, 2}`, while `(Ωhat, βhat) = (3, 4)` realizes `{{1, 5}}`, `{{0, 5}}`, `{{0, 1}}` and
`(Ωhat, βhat) = (4, 3)` on `{0, 1, 2, 5}` is feasible with `phantomDoF = 8`. -/
theorem example1_phantom_pktIdx_discrepancy_and_repair :
    let G : Fin 10 → ℕ := example1Network.numRxAntennas
    let K_mc3 : Finset (Fin 10) := {0, 1, 5}
    let β3 : Fin 10 → ℕ := fun k ↦ phantomStreams 4 (G k)
    (packetIndexSet K_mc3 2 0).card = 1 ∧
      ({1, 2} : Finset (Fin 10)) ∉ packetIndexSet K_mc3 2 0 ∧
      packetIndexSet K_mc3 2 0 = {{1, 5}} ∧
      packetIndexSet K_mc3 2 1 = {{0, 5}} ∧
      packetIndexSet K_mc3 2 5 = {{0, 1}} ∧
      (∃ (P : ∀ k, Fin (β3 k) → Finset (Fin 10))
          (H : ∀ k, Matrix (Fin (G k)) (Fin 4) ℂ)
          (U : ∀ k, Matrix (Fin (G k)) (Fin (β3 k)) ℂ)
          (w : ∀ k, Fin (β3 k) → Fin 4 → ℂ),
          (∀ k ∈ K_mc3, ∀ j,
            P k j ∈ packetIndexSet K_mc3 2 k ∧
              w k j ∈ beamformerNullspace K_mc3 (P k j) k H U) ∧
            (∀ k ∈ K_mc3, effectiveMimoChannel (H k) (U k) (w k) = 1)) ∧
      PhantomFeasible 4 4 2 4 3 ∧
      phantomDoF 10 4 4 3 4 ![2, 4] ![5, 5] (fun j ↦ phantomStreams 3 (![2, 4] j)) = 8 := by
  intro G K_mc3 β3
  have hreal3 := exists_linearly_decodable_zeroIntf_realization 10 4 2 4 4
    example1_phantom_params.1 G K_mc3 (by decide)
  have hfeas43 : PhantomFeasible 4 4 2 4 3 := by rw [phantomFeasible_def]; decide
  have hdof43 :
      phantomDoF 10 4 4 3 4 ![2, 4] ![5, 5] (fun j ↦ phantomStreams 3 (![2, 4] j)) = 8 := by
    rw [phantomDoF_def, Finset.sum_filter, Fin.sum_univ_two]
    simp only [phantomStreams_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, hreal3, hfeas43, hdof43⟩ <;>
    (simp only [K_mc3, packetIndexSet_def]; decide)

/-- Explicit `{-1, 0, 1}`-valued complex MIMO zero-forcing realization of a 4-subpacket Phantom
unicast transmission serving 2 parallel streams to user `0` and 2 parallel streams to user `1` on
`example1Network` (`K_uc = {0, 1}`, `L = 4`) without cache cancellation (`P = fun _ _ ↦ ∅`, so
`userCachedInterference = 0`), achieving `effectiveMimoChannel = 1` and exact noiseless linear
recovery of arbitrary 2-stream symbol vectors at both users. -/
theorem example1_phantom_uc_tx_realization :
    let G : Fin 10 → ℕ := example1Network.numRxAntennas
    let K_uc : Finset (Fin 10) := {0, 1}
    let P : Fin 10 → Fin 2 → Finset (Fin 10) := fun _ _ ↦ ∅
    ∃ (H : ∀ k, Matrix (Fin (G k)) (Fin 4) ℂ)
      (U : ∀ k, Matrix (Fin (G k)) (Fin 2) ℂ)
      (w : Fin 10 → Fin 2 → Fin 4 → ℂ),
      (∀ k r c, H k r c ∈ ({-1, 0, 1} : Set ℂ)) ∧
        (∀ k r j, U k r j ∈ ({-1, 0, 1} : Set ℂ)) ∧
        (∀ k j c, w k j c ∈ ({-1, 0, 1} : Set ℂ)) ∧
        (∀ k ∈ K_uc, ∀ j, w k j ∈ beamformerNullspace K_uc ∅ k H U) ∧
        (∀ k ∈ K_uc, effectiveMimoChannel (H k) (U k) (w k) = 1) ∧
        (∀ (sym : Fin 10 → Fin 2 → ℂ) (k : Fin 10), k ∈ K_uc →
          userCachedInterference K_uc P k (H k) sym w = 0 ∧
            (effectiveMimoChannel (H k) (U k) (w k))⁻¹ *ᵥ
              ((U k)ᴴ *ᵥ userRxSignal (H k) (phantomTxSignal K_uc (fun _ ↦ 2) sym w) 0) =
                sym k) := by
  intro G K_uc P
  let R : Fin 10 → Matrix (Fin 2) (Fin 4) ℂ := fun k ↦
    if k = 0 then Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]
    else Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1]]
  let H : ∀ k, Matrix (Fin (G k)) (Fin 4) ℂ := fun k ↦
    Matrix.of fun r c ↦ if hr : r.1 < 2 then R k ⟨r.1, hr⟩ c else 0
  let U : ∀ k, Matrix (Fin (G k)) (Fin 2) ℂ := fun _ ↦
    Matrix.of fun r j ↦ if r.1 = j.1 then 1 else 0
  let w : Fin 10 → Fin 2 → Fin 4 → ℂ := fun k ↦
    if k = 0 then ![![1, 0, 0, 0], ![0, 1, 0, 0]]
    else if k = 1 then ![![0, 0, 1, 0], ![0, 0, 0, 1]]
    else 0
  have hG2 : ∀ k : Fin 10, 2 ≤ G k := fun k ↦ by
    dsimp only [G]; rw [example1Network_rx_eq]; split_ifs <;> omega
  have hUH : ∀ k : Fin 10, (U k)ᴴ * H k = R k := fun k ↦
    rectU_conjTranspose_mul_rectH (hG2 k) (R k)
  have hR_mem : ∀ k (r2 : Fin 2) c, R k r2 c ∈ ({-1, 0, 1} : Set ℂ) := by
    intro k r2 c; dsimp only [R]; split_ifs <;> fin_cases r2 <;> fin_cases c <;> simp
  have hH_mem : ∀ k r c, H k r c ∈ ({-1, 0, 1} : Set ℂ) := by
    intro k r c; dsimp only [H, Matrix.of_apply]
    split_ifs with hr
    · exact hR_mem k ⟨r.1, hr⟩ c
    · simp
  have hU_mem : ∀ k r j, U k r j ∈ ({-1, 0, 1} : Set ℂ) := by
    intro k r j; dsimp only [U, Matrix.of_apply]; split_ifs <;> simp
  have hw_mem : ∀ k j c, w k j c ∈ ({-1, 0, 1} : Set ℂ) := by
    intro k j c; dsimp only [w]; split_ifs <;> fin_cases j <;> fin_cases c <;> simp
  have hnull : ∀ k ∈ K_uc, ∀ j, w k j ∈ beamformerNullspace K_uc ∅ k H U := by
    intro k hk j
    have hk_cases : k = 0 ∨ k = 1 := by dsimp only [K_uc] at hk; simpa using hk
    rw [mem_beamformerNullspace_iff]
    intro k' hk'
    rw [Matrix.mulVec_mulVec, hUH k']
    rw [interferingUsers_def] at hk'
    rcases hk_cases with rfl | rfl <;> fin_cases j <;>
      (dsimp [K_uc] at hk'; fin_cases k' <;> simp at hk';
       ext i; fin_cases i <;> simp [R, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
  have heff : ∀ k ∈ K_uc, effectiveMimoChannel (H k) (U k) (w k) = 1 := by
    intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by dsimp only [K_uc] at hk; simpa using hk
    rw [effectiveMimoChannel_def, hUH k]
    rcases hk_cases with rfl | rfl <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [R, w, Matrix.mul_apply, Fin.sum_univ_four])
  refine ⟨H, U, w, hH_mem, hU_mem, hw_mem, hnull, heff, ?_⟩
  intro sym k hk
  have hcache : userCachedInterference K_uc P k (H k) sym w = 0 := by
    simp [userCachedInterference_def, P]
  refine ⟨hcache, ?_⟩
  have hunit : IsUnit ((U k)ᴴ * H k * txBeamformerMatrix (w k)) := by
    rw [← effectiveMimoChannel_def, heff k hk]; exact isUnit_one
  have hdec := phantom_linear_decodability_noiseless K_uc P k H U sym w hk
    (fun k'' hk'' j ↦ hnull k'' hk'' j) hunit
  rwa [hcache, sub_zero, ← effectiveMimoChannel_def] at hdec

/-! ### Section 3: Section IV Numerical Separations (Tables Ia–Ic and Table II) -/

/-- Exact rational DoF separation for `K = 100, L = 12, G = ![2, 4], Kg = ![25, 75], γ = 0.04`
(`t = 4, tj = ![1, 3]`): `DoF_minG = 20 < DoF_Grouping = 224 / 11 < DoF_Phantom = 672 / 31` at
`(Ωhat, βhat) = (7, 4)`. -/
theorem table1a_separation :
    symMimoMaxDoF 100 12 2 4 = 20 ∧
      groupingOptimalDoF 2 12 ![2, 4] ![25, 75] ![1, 3] = 224 / 11 ∧
      PhantomFeasible 12 4 4 7 4 ∧
      phantomDoF 100 12 7 4 4 ![2, 4] ![25, 75] (fun j ↦ phantomStreams 4 (![2, 4] j)) =
        672 / 31 ∧
      ((20 : ℝ) < 224 / 11 ∧ (224 / 11 : ℝ) < 672 / 31) := by
  have hminG : symMimoMaxDoF 100 12 2 4 = 20 :=
    symMimoMaxDoF_rx2_of_eq (Ωstar := 10) (by omega) (by omega) (by omega) (by omega)
  have hg1 : symMimoMaxDoF 25 12 2 1 = 14 :=
    symMimoMaxDoF_rx2_of_eq (Ωstar := 7) (by omega) (by omega) (by omega) (by omega)
  have hg2 : symMimoMaxDoF 75 12 4 3 = 24 := symMimoMaxDoF_tx12_rx4 (by omega) (by omega)
  have hgrp : groupingOptimalDoF 2 12 ![2, 4] ![25, 75] ![1, 3] = 224 / 11 := by
    rw [groupingOptimalDoF_def, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hg1, hg2]; norm_num
  have hfeas : PhantomFeasible 12 4 4 7 4 := by rw [phantomFeasible_def]; decide
  have hph :
      phantomDoF 100 12 7 4 4 ![2, 4] ![25, 75] (fun j ↦ phantomStreams 4 (![2, 4] j)) =
        672 / 31 := by
    rw [phantomDoF_def, Finset.sum_filter, Fin.sum_univ_two]
    simp only [phantomStreams_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  exact ⟨hminG, hgrp, hfeas, hph, by norm_num⟩

/-- Regime reversal for `K = 100, L = 12, G = ![2, 4], γ = 0.04`: when `K_{(1)} ≥ K_{(2)}`,
Grouping achieves `160 / 9 < 20` on `![50, 50]` and `192 / 11 < 20` on `![75, 25]`, both strictly
below `DoF_minG = 20`. -/
theorem table1bc_separations :
    groupingOptimalDoF 2 12 ![2, 4] ![50, 50] ![2, 2] = 160 / 9 ∧
      groupingOptimalDoF 2 12 ![2, 4] ![75, 25] ![3, 1] = 192 / 11 ∧
      ((160 / 9 : ℝ) < 20 ∧ (192 / 11 : ℝ) < 20) := by
  have hb1 : symMimoMaxDoF 50 12 2 2 = 16 :=
    symMimoMaxDoF_rx2_of_eq (Ωstar := 8) (by omega) (by omega) (by omega) (by omega)
  have hb2 : symMimoMaxDoF 50 12 4 2 = 20 := symMimoMaxDoF_tx12_rx4 (by omega) (by omega)
  have hc1 : symMimoMaxDoF 75 12 2 3 = 18 :=
    symMimoMaxDoF_rx2_of_eq (Ωstar := 9) (by omega) (by omega) (by omega) (by omega)
  have hc2 : symMimoMaxDoF 25 12 4 1 = 16 := symMimoMaxDoF_tx12_rx4 (by omega) (by omega)
  have hgrpb : groupingOptimalDoF 2 12 ![2, 4] ![50, 50] ![2, 2] = 160 / 9 := by
    rw [groupingOptimalDoF_def, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hb1, hb2]; norm_num
  have hgrpc : groupingOptimalDoF 2 12 ![2, 4] ![75, 25] ![3, 1] = 192 / 11 := by
    rw [groupingOptimalDoF_def, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hc1, hc2]; norm_num
  exact ⟨hgrpb, hgrpc, by norm_num⟩

/-- Large-scale regime separations for `K = 500, L = 12, G = ![2, 4]`:
- At `γ = 0.1` (`Kg = ![10, 490], t = 50, tj = ![1, 49]`): `DoF_minG = 112 < DoF_Grouping =
  72800 / 447 < DoF_Phantom = 63600 / 353` at `(Ωhat, βhat) = (53, 4)`.
- At `γ = 0.01` (`Kg = ![200, 300], t = 5, tj = ![2, 3]`): `DoF_Grouping = 20 < 22 = DoF_minG`. -/
theorem table2_scalability_separations :
    symMimoMaxDoF 500 12 2 50 = 112 ∧
      groupingOptimalDoF 2 12 ![2, 4] ![10, 490] ![1, 49] = 72800 / 447 ∧
      PhantomFeasible 12 4 50 53 4 ∧
      phantomDoF 500 12 53 4 4 ![2, 4] ![10, 490] (fun j ↦ phantomStreams 4 (![2, 4] j)) =
        63600 / 353 ∧
      ((112 : ℝ) < 72800 / 447 ∧ (72800 / 447 : ℝ) < 63600 / 353) ∧
      symMimoMaxDoF 500 12 2 5 = 22 ∧
      groupingOptimalDoF 2 12 ![2, 4] ![200, 300] ![2, 3] = 20 ∧
      groupingOptimalDoF 2 12 ![2, 4] ![200, 300] ![2, 3] < (symMimoMaxDoF 500 12 2 5 : ℝ) := by
  have hminG_hi : symMimoMaxDoF 500 12 2 50 = 112 :=
    symMimoMaxDoF_rx2_of_eq (Ωstar := 56) (by omega) (by omega) (by omega) (by omega)
  have hg1_hi : symMimoMaxDoF 10 12 2 1 = 14 :=
    symMimoMaxDoF_rx2_of_eq (Ωstar := 7) (by omega) (by omega) (by omega) (by omega)
  have hg2_hi : symMimoMaxDoF 490 12 4 49 = 208 := symMimoMaxDoF_tx12_rx4 (by omega) (by omega)
  have hgrp_hi : groupingOptimalDoF 2 12 ![2, 4] ![10, 490] ![1, 49] = 72800 / 447 := by
    rw [groupingOptimalDoF_def, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hg1_hi, hg2_hi]; norm_num
  have hfeas_hi : PhantomFeasible 12 4 50 53 4 := by
    rw [phantomFeasible_def]
    have hsymm : Nat.choose (53 - 1) 50 = Nat.choose 52 2 := by
      simpa using Nat.choose_symm (n := 52) (k := 2) (by omega)
    rw [hsymm, Nat.choose_two_right]; norm_num
  have hph_hi :
      phantomDoF 500 12 53 4 4 ![2, 4] ![10, 490] (fun j ↦ phantomStreams 4 (![2, 4] j)) =
        63600 / 353 := by
    rw [phantomDoF_def, Finset.sum_filter, Fin.sum_univ_two]
    simp only [phantomStreams_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hminG_lo : symMimoMaxDoF 500 12 2 5 = 22 :=
    symMimoMaxDoF_rx2_of_eq (Ωstar := 11) (by omega) (by omega) (by omega) (by omega)
  have hg1_lo : symMimoMaxDoF 200 12 2 2 = 16 :=
    symMimoMaxDoF_rx2_of_eq (Ωstar := 8) (by omega) (by omega) (by omega) (by omega)
  have hg2_lo : symMimoMaxDoF 300 12 4 3 = 24 := symMimoMaxDoF_tx12_rx4 (by omega) (by omega)
  have hgrp_lo : groupingOptimalDoF 2 12 ![2, 4] ![200, 300] ![2, 3] = 20 := by
    rw [groupingOptimalDoF_def, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hg1_lo, hg2_lo]; norm_num
  refine ⟨hminG_hi, hgrp_hi, hfeas_hi, hph_hi, by norm_num, hminG_lo, hgrp_lo, ?_⟩
  rw [hgrp_lo, hminG_lo]; norm_num

end

end Papers.arxiv_2501_10854
