module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangshuo Zhou, Zechun Hu, Renming Song,
   "Favorite sites of one-dimensional asymmetric simple random walk", arXiv:2511.02316v1,
   https://arxiv.org/abs/2511.02316. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.BorelCantelli
public import Papers.arxiv_2511_02316.LevelEvents

/-!
# Theorem 1.2 Level Upper and Lower Bounds

Formalizes the level-maximum upper- and lower-bound estimates used in the proof of Theorem 1.2
from Section 3 of Guangshuo Zhou, Zechun Hu, and Renming Song, *Favorite sites of one-dimensional
asymmetric simple random walk* (`arXiv:2511.02316v1`):
* Upper bound: Equation (4.14), the strong-Markov product bound on
  $\mathbf{P}(\{\mathcal{G}_m > I_m\} \cap K_m)$, and the Borel–Cantelli bound
  $\mathcal{G}_m \le I_m$ eventually almost surely.
* Lower bound: Equation (4.15), Equation (4.17), the level filtration $\mathcal{F}_{T_{m+1}^1}$,
  the conditional lower bound $\mathbf{P}(C_m^r \mid \mathcal{F}_m^1) \ge (1 - 2q)^r$, and the
  generalized second Borel–Cantelli conclusion that $C_m^{J_m}$, $B_m^{J_m}$, and
  $\{\mathcal{G}_m \ge J_m\}$ occur infinitely often almost surely.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_02316

/-! ### 1. Theorem 1.2 Upper Bound (`Hu-Song-Zhou-11-4.tex:612-632`) -/

/-- **Equation (4.14)** (`eq:4.14`, `Hu-Song-Zhou-11-4.tex:613-619`). -/
theorem timeT_gap_ge_half_on_eventK {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' < 1 / 2) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → ∀ k : ℕ, ∀ s : ℕ → ℤ,
      {n : ℕ | k + 1 ≤ visitedAtLeastCount s m n}.Nonempty →
      {n : ℕ | 1 ≤ visitedAtLeastCount s (m + 1) n}.Nonempty →
      s ∈ eventC m (k + 1) ∩ eventK p ε' m →
      ∀ j : ℕ, 1 ≤ j → j ≤ k →
        (m : ℝ) / 2 ≤ (timeT m (j + 1) s : ℝ) - (timeT m j s : ℝ) ∧
        ∀ n : ℕ, timeT m j s < n → (n : ℝ) < (timeT m j s : ℝ) + (m : ℝ) / 2 →
          s n ≠ s (timeT m j s) := by
  obtain ⟨M', hM'1, hM'⟩ := exists_large_m_log_bound hp hp1 hε'0 hε'1
  have hlam : 0 < lambdaParam p := lambdaParam_pos hp hp1
  let B₀ : ℝ := 2 * (1 + ε' / 2) * lambdaParam p * Real.log 2
  refine ⟨max M' (⌈B₀ / (1 - (1 + ε' / 2) / 2)⌉₊ + 1), le_trans hM'1 (le_max_left _ _),
    fun m hmM₀ k s hne hne1 ⟨hCk1, hKm⟩ j hj1 hjk ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_trans hM'1 (le_max_left _ _)) hmM₀
  have hne_m1 : {n : ℕ | 1 ≤ visitedAtLeastCount s m n}.Nonempty :=
    let ⟨N, hN⟩ := hne; ⟨N, le_trans (by omega : 1 ≤ k + 1) hN⟩
  have hKm_mem : ∀ n : ℕ, Real.exp ((m : ℝ) / (4 * lambdaParam p)) ≤ (n : ℝ) →
      s ∈ eventD p ε' n ∧ s ∈ eventE p ε' n := fun n hn ↦ by
    simp only [eventK_def, Set.mem_iInter, Set.mem_inter_iff] at hKm; exact hKm n hn
  let n₀ : ℕ := ⌈Real.exp ((m : ℝ) / (4 * lambdaParam p))⌉₊
  have hexp_le_n₀ : Real.exp ((m : ℝ) / (4 * lambdaParam p)) ≤ (n₀ : ℝ) := Nat.le_ceil _
  have hlog_n₀ : Real.log (n₀ : ℝ) ≤ (m : ℝ) / (4 * lambdaParam p) + Real.log 2 := by
    have hlt : (n₀ : ℝ) ≤ 2 * Real.exp ((m : ℝ) / (4 * lambdaParam p)) := by
      linarith [Nat.ceil_lt_add_one (Real.exp_pos ((m : ℝ) / (4 * lambdaParam p))).le,
        Real.one_le_exp (by positivity : (0 : ℝ) ≤ (m : ℝ) / (4 * lambdaParam p))]
    exact (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hexp_le_n₀) hlt).trans_eq
      (by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring)
  have hn₀_lt_Tm1 : n₀ < timeT m 1 s := by
    have hmax_lt : maxLocalTime s n₀ < m := by
      have hD₀' := (hKm_mem n₀ hexp_le_n₀).1
      rw [eventD_def, Set.mem_ofPred_eq] at hD₀'
      have hD₀ := hD₀'.2
      have hdiv : B₀ / (1 - (1 + ε' / 2) / 2) < (m : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by
        exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hmM₀))
      have hB₀_lt : B₀ < (1 - (1 + ε' / 2) / 2) * (m : ℝ) := by
        linarith [(div_lt_iff₀ (by linarith : 0 < 1 - (1 + ε' / 2) / 2)).mp hdiv]
      have hcalc :
          2 * (1 + ε' / 2) * lambdaParam p * ((m : ℝ) / (4 * lambdaParam p) + Real.log 2) =
            ((1 + ε' / 2) / 2) * (m : ℝ) + B₀ := by dsimp [B₀]; field_simp [hlam.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left hlog_n₀
        (mul_nonneg (by linarith) hlam.le : 0 ≤ 2 * (1 + ε' / 2) * lambdaParam p)
      exact_mod_cast (show (maxLocalTime s n₀ : ℝ) < (m : ℝ) by linarith)
    by_contra! hle; have := maxLocalTime_mono s hle
    rw [maxLocalTime_timeT_one_eq hm1 hne_m1] at this; omega
  have hexp_le_Tm1 : Real.exp ((m : ℝ) / (4 * lambdaParam p)) ≤ (timeT m 1 s : ℝ) :=
    hexp_le_n₀.trans (by exact_mod_cast hn₀_lt_Tm1.le)
  have hT1_le_Tj : timeT m 1 s ≤ timeT m j s := (eq_or_lt_of_le hj1).elim (fun e ↦ e ▸ le_rfl)
    (fun h ↦ (timeT_strictMono_of_nonempty hm1 hne h (by omega)).le)
  have hTj_lt_Tj1 : timeT m j s < timeT m (j + 1) s :=
    timeT_strictMono_of_nonempty hm1 hne (Nat.lt_succ_self j) (by omega)
  have hTj1_le_Tk1 : timeT m (j + 1) s ≤ timeT m (k + 1) s := (eq_or_lt_of_le hjk).elim
    (fun e ↦ e ▸ le_rfl)
    (fun h ↦ (timeT_strictMono_of_nonempty hm1 hne (Nat.succ_lt_succ h) le_rfl).le)
  have hTk1_lt_Tnext : timeT m (k + 1) s < timeT (m + 1) 1 s := by
    rwa [eventC_def, Set.mem_ofPred_eq] at hCk1
  have hgap_ge : (m : ℝ) / 2 ≤ (timeT m (j + 1) s : ℝ) - (timeT m j s : ℝ) := by
    by_contra! hlt_gap
    have hTj1_le_n' : timeT m (j + 1) s ≤ timeT m j s + m / 2 := by
      have hdiff : ((timeT m (j + 1) s - timeT m j s : ℕ) : ℝ) < (m : ℝ) / 2 := by
        rw [Nat.cast_sub hTj_lt_Tj1.le]; linarith
      have h2 : 2 * (timeT m (j + 1) s - timeT m j s) < m := by
        exact_mod_cast (by linarith :
          (2 : ℝ) * ((timeT m (j + 1) s - timeT m j s : ℕ) : ℝ) < (m : ℝ))
      omega
    have hTnext_le := timeT_next_le_exp_of_eventD hp hp1 hε'1 hne1
      (hKm_mem (timeT (m + 1) 1 s)
        (hexp_le_Tm1.trans (by exact_mod_cast (by omega : timeT m 1 s ≤ _)))).1
    have hloc1 : m ≤ localTime s (s (timeT m j s)) (timeT m j s + m / 2) := by
      have heq := localTime_locL_eq_of_nonempty hm1 hne hj1 (by omega)
      rw [locL_def] at heq; exact heq.symm.le.trans (localTime_mono s _ (Nat.le_add_right _ _))
    have hloc2 : m ≤ localTime s (s (timeT m (j + 1) s)) (timeT m j s + m / 2) := by
      have heq := localTime_locL_eq_of_nonempty hm1 hne (by omega : 1 ≤ j + 1) (by omega)
      rw [locL_def] at heq; exact heq.symm.le.trans (localTime_mono s _ hTj1_le_n')
    exact false_of_close_thick_hits_on_E hp hp1 hε'1 (hM' m (le_trans (le_max_left _ _) hmM₀))
      (visitedAtLeastFinset_timeT_step hm1 hne hj1 (by omega)).1 hTj_lt_Tj1 (by linarith)
      (by
        rw [← locL_def m j s, ← locL_def m (j + 1) s]
        exact locL_ne_of_lt hm1 hne hj1 (Nat.lt_succ_self j) (by omega))
      (hexp_le_Tm1.trans (by exact_mod_cast hT1_le_Tj))
      ((by exact_mod_cast (by omega : timeT m j s ≤ timeT (m + 1) 1 s) :
        (timeT m j s : ℝ) ≤ (timeT (m + 1) 1 s : ℝ)).trans hTnext_le)
      (hKm_mem (timeT m j s + m / 2)
        (hexp_le_Tm1.trans (by exact_mod_cast (by omega : timeT m 1 s ≤ _)))).2 hloc1 hloc2
  refine ⟨hgap_ge, fun n hnj hn_lt hsn ↦ ?_⟩
  have hn_lt_Tnext : n < timeT (m + 1) 1 s := by
    have : n < timeT m (j + 1) s :=
      Nat.cast_lt.mp (by linarith : (n : ℝ) < (timeT m (j + 1) s : ℝ))
    omega
  have hloc_j := localTime_locL_eq_of_nonempty hm1 hne hj1 (by omega)
  rw [locL_def] at hloc_j
  have hloc_n : m + 1 ≤ localTime s (s (timeT m j s)) n := by
    have hsucc := localTime_succ s (s (timeT m j s)) (n - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), ite_eq_left hsn] at hsucc
    have := hloc_j.symm.le.trans (localTime_mono s _ (by omega : timeT m j s ≤ n - 1))
    omega
  obtain ⟨heq1, _, _⟩ := timeT_eq_sInf_and_count_eq (by omega : 1 ≤ m + 1) hne1
  have hle1 : timeT (m + 1) 1 s ≤ n := by
    refine heq1 ▸ Nat.sInf_le ?_
    rw [Set.mem_ofPred_eq, visitedAtLeastCount_def]
    exact Finset.card_pos.mpr
      ⟨s (timeT m j s), (mem_visitedAtLeastFinset_iff (by omega)).mpr hloc_n⟩
  omega

private theorem stoppingTimeT_succ_of_eq_coe' {m k t : ℕ} {s : ℕ → ℤ}
    (ht : stoppingTimeT m k s = (t : WithTop ℕ)) :
    stoppingTimeT m (k + 1) s = by
      classical
      exact if h : ∃ n : ℕ, t < n ∧ visitedAtLeastCount s m n = k + 1 then
        ((Nat.find h : ℕ) : WithTop ℕ) else ⊤ := by
  rw [stoppingTimeT_succ, ht]; rfl

private theorem stoppingTimeT_eq_of_eqOn_Iic' {m k N : ℕ} {s₁ s₂ : ℕ → ℤ}
    (h : ∀ n ≤ N, s₁ n = s₂ n) (hle : stoppingTimeT m k s₁ ≤ (N : WithTop ℕ)) :
    stoppingTimeT m k s₁ = stoppingTimeT m k s₂ := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hne₁ : stoppingTimeT m (k + 1) s₁ ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top N))
    obtain ⟨heq₁_k1, hall₁⟩ := stoppingTimeT_eq_coe_timeT_of_ne_top hne₁
    obtain ⟨heq₁_k, htk_le⟩ := hall₁ k (Nat.le_succ k)
    have htk1_le_N : timeT m (k + 1) s₁ ≤ N :=
      WithTop.coe_le_coe.mp (by rwa [heq₁_k1] at hle)
    have ih_k := ih (by rw [heq₁_k]; exact WithTop.coe_le_coe.mpr (le_trans htk_le htk1_le_N))
    have hsucc₁ := stoppingTimeT_succ_of_eq_coe' heq₁_k
    have hsucc₂ := stoppingTimeT_succ_of_eq_coe' (ih_k.symm.trans heq₁_k)
    by_cases hex₁ : ∃ n : ℕ, timeT m k s₁ < n ∧ visitedAtLeastCount s₁ m n = k + 1
    · rw [dite_eq_left hex₁] at hsucc₁
      have hfind₁_le : Nat.find hex₁ ≤ N := WithTop.coe_le_coe.mp (by rwa [hsucc₁] at hle)
      have hspec₁ := Nat.find_spec hex₁
      have hcnt_eq : ∀ n ≤ N, visitedAtLeastCount s₁ m n = visitedAtLeastCount s₂ m n :=
        fun n hn ↦ visitedAtLeastCount_congr fun i hi ↦ h i (le_trans hi hn)
      have hex₂ : ∃ n : ℕ, timeT m k s₁ < n ∧ visitedAtLeastCount s₂ m n = k + 1 :=
        ⟨Nat.find hex₁, hspec₁.1, (hcnt_eq _ hfind₁_le).symm.trans hspec₁.2⟩
      rw [dite_eq_left hex₂] at hsucc₂
      have hfind₂_le : Nat.find hex₂ ≤ Nat.find hex₁ :=
        Nat.find_min' hex₂ ⟨hspec₁.1, (hcnt_eq _ hfind₁_le).symm.trans hspec₁.2⟩
      have hspec₂ := Nat.find_spec hex₂
      rw [hsucc₁, hsucc₂, le_antisymm
        (Nat.find_le ⟨hspec₂.1, (hcnt_eq _ (le_trans hfind₂_le hfind₁_le)).trans hspec₂.2⟩)
        hfind₂_le]
    · rw [dite_eq_right hex₁] at hsucc₁; exact absurd hsucc₁ hne₁

private theorem timeT_eq_of_eqOn_Iic_of_le' {m k N : ℕ} {s₁ s₂ : ℕ → ℤ}
    (h : ∀ n ≤ N, s₁ n = s₂ n) (hle : stoppingTimeT m k s₁ ≤ (N : WithTop ℕ)) :
    ∀ j ≤ k, timeT m j s₁ = timeT m j s₂ ∧ timeT m j s₁ ≤ N := by
  have hne₁ : stoppingTimeT m k s₁ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top N))
  obtain ⟨heq₁_k, hall₁⟩ := stoppingTimeT_eq_coe_timeT_of_ne_top hne₁
  have htk_le : timeT m k s₁ ≤ N := WithTop.coe_le_coe.mp (by rwa [heq₁_k] at hle)
  intro j hj; obtain ⟨heq₁_j, htj_le⟩ := hall₁ j hj
  have htj_le_N := le_trans htj_le htk_le
  have hst_eq := stoppingTimeT_eq_of_eqOn_Iic' h
    (by rw [heq₁_j]; exact WithTop.coe_le_coe.mpr htj_le_N)
  obtain ⟨heq₂_j, _⟩ := stoppingTimeT_eq_coe_timeT_of_ne_top
    (by rw [← hst_eq, heq₁_j]; exact WithTop.coe_ne_top)
  exact ⟨WithTop.coe_inj.mp (heq₁_j.symm.trans (hst_eq.trans heq₂_j)), htj_le_N⟩

private theorem measurableSet_stoppingTimeT_of_eqOn_Iic (m k : ℕ) (A : Set (ℕ → ℤ))
    (hA : ∀ (N : ℕ) {u v : ℕ → ℤ}, (∀ n ≤ N, u n = v n) →
      stoppingTimeT m k u = (N : WithTop ℕ) → u ∈ A → v ∈ A) :
    MeasurableSet[(isStoppingTime_stoppingTimeT m k).measurableSpace]
      (A ∩ {s | stoppingTimeT m k s ≠ ⊤}) := by
  have hunion : A ∩ {s | stoppingTimeT m k s ≠ ⊤} =
      ⋃ N : ℕ, (A ∩ {s | stoppingTimeT m k s = (N : WithTop ℕ)}) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, WithTop.ne_top_iff_exists]
    exact ⟨fun ⟨hs, N, hN⟩ ↦ ⟨N, hs, hN.symm⟩, fun ⟨N, hs, hN⟩ ↦ ⟨hs, N, hN.symm⟩⟩
  rw [hunion]
  refine MeasurableSet.iUnion fun N ↦
    ((isStoppingTime_stoppingTimeT m k).measurableSet_inter_eq_iff A N).mpr ?_
  refine measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ ?_
  have hsymm : ∀ n ≤ N, s₂ n = s₁ n := fun n hn ↦ (h n hn).symm
  have hst_iff :
      stoppingTimeT m k s₁ = (N : WithTop ℕ) ↔ stoppingTimeT m k s₂ = (N : WithTop ℕ) :=
    ⟨fun h1 ↦ by rw [← stoppingTimeT_eq_of_eqOn_Iic' h h1.le, h1],
     fun h2 ↦ by rw [← stoppingTimeT_eq_of_eqOn_Iic' hsymm h2.le, h2]⟩
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hA N h h2 h1, hst_iff.mp h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hA N hsymm h2 h1, hst_iff.mpr h2⟩⟩

private def gapNoReturnEvent (m j : ℕ) : Set (ℕ → ℤ) :=
  {s : ℕ → ℤ | (m : ℝ) / 2 ≤ (timeT m (j + 1) s : ℝ) - (timeT m j s : ℝ) ∧
    ∀ n : ℕ, timeT m j s < n → (n : ℝ) < (timeT m j s : ℝ) + (m : ℝ) / 2 →
      s n ≠ s (timeT m j s)}

private def noReturnHalfEvent (m : ℕ) : Set (ℕ → ℤ) :=
  {w : ℕ → ℤ | ∀ i : ℕ, 1 ≤ i → (i : ℝ) < (m : ℝ) / 2 → w i ≠ w 0}

private theorem measurableSet_noReturnHalfEvent (m : ℕ) :
    MeasurableSet (noReturnHalfEvent m) := by
  rw [show noReturnHalfEvent m =
    ⋂ (i : ℕ) (_ : 1 ≤ i) (_ : (i : ℝ) < (m : ℝ) / 2), {w : ℕ → ℤ | w i ≠ w 0} by
    ext w; simp [noReturnHalfEvent]]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    Filtration.piLE.le i _ (measurableSet_piLE_of_eqOn_Iic fun _ _ hs ↦ by
      simp [hs 0 (Nat.zero_le i), hs i le_rfl])

private theorem walkLaw_noReturnHalfEvent (p : unitInterval) (m : ℕ) (z : ℤ) :
    walkLaw p z (noReturnHalfEvent m) = walkLaw0 p (noReturnBeforeEvent ⌈(m : ℝ) / 2⌉₊) := by
  have hlaw : walkLaw p z = (walkLaw0 p).map (fun w n ↦ w n + z) := by
    simpa only [walkLaw0_apply, zero_add] using (walkLaw_map_add p 0 z).symm
  rw [hlaw, Measure.map_apply (by fun_prop) (measurableSet_noReturnHalfEvent m)]
  refine measure_congr ?_
  have h0 : ∀ᵐ w ∂walkLaw0 p, w 0 = 0 := by
    rw [walkLaw0_def]; exact markovChainLaw_dirac_ae_apply_zero (integerWalk p) 0
  filter_upwards [h0] with w hw0
  simp only [Set.mem_preimage, noReturnHalfEvent, noReturnBeforeEvent_def, Set.mem_ofPred_eq, hw0,
    zero_add]
  exact forall_congr' fun i ↦ imp_congr_right fun _ ↦
    imp_congr (Nat.lt_ceil (a := (m : ℝ) / 2)).symm (by constructor <;> intro h <;> omega)

private theorem walkLaw0_iInter_gapNoReturnEvent_le {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    walkLaw0 p (⋂ j ∈ Set.Icc 1 k, gapNoReturnEvent m j) ≤
      (walkLaw0 p (noReturnBeforeEvent ⌈(m : ℝ) / 2⌉₊)) ^ k := by
  have hp0 : 0 < (p : ℝ) := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    let A := ⋂ j ∈ Set.Icc 1 k, gapNoReturnEvent m j
    have hτ := isStoppingTime_stoppingTimeT m (k + 1)
    have hA_m : MeasurableSet[hτ.measurableSpace] (A ∩ {s | stoppingTimeT m (k + 1) s ≠ ⊤}) :=
      measurableSet_stoppingTimeT_of_eqOn_Iic m (k + 1) A fun N u v huv hstu hu ↦ by
        have htimes := timeT_eq_of_eqOn_Iic_of_le' huv hstu.le
        simp only [A, gapNoReturnEvent, Set.mem_iInter, Set.mem_Icc, Set.mem_ofPred_eq] at hu ⊢
        intro j ⟨hj1, hjk⟩; obtain ⟨hgap, hno⟩ := hu j ⟨hj1, hjk⟩
        obtain ⟨htj_eq, htj_le⟩ := htimes j (by omega)
        obtain ⟨htj1_eq, htj1_le⟩ := htimes (j + 1) (by omega)
        rw [← htj_eq, ← htj1_eq]
        refine ⟨hgap, fun n hnj hn_lt ↦ ?_⟩
        have hn_le : n ≤ N := le_trans (Nat.cast_lt.mp (by linarith : (n : ℝ) < _)).le htj1_le
        rw [← huv n hn_le, ← huv (timeT m j u) htj_le]; exact hno n hnj hn_lt
    have hsub : (⋂ j ∈ Set.Icc 1 (k + 1), gapNoReturnEvent m j) ∩
        {s | stoppingTimeT m (k + 1) s ≠ ⊤} ⊆
        (A ∩ {s | stoppingTimeT m (k + 1) s ≠ ⊤}) ∩
          stoppedValue (fun n ↦ (shift ℤ)^[n]) (stoppingTimeT m (k + 1)) ⁻¹'
            noReturnHalfEvent m := by
      rintro s ⟨hs, hne⟩; obtain ⟨hτ_eq, _⟩ := stoppingTimeT_eq_coe_timeT_of_ne_top hne
      have hθ : stoppedValue (fun n ↦ (shift ℤ)^[n]) (stoppingTimeT m (k + 1)) s =
          (shift ℤ)^[timeT m (k + 1) s] s := stoppedValue_of_eq hτ_eq
      simp only [Set.mem_iInter, Set.mem_Icc] at hs
      have hA_mem : s ∈ A := by
        simp only [A, Set.mem_iInter, Set.mem_Icc]
        exact fun j ⟨h1, h2⟩ ↦ hs j ⟨h1, Nat.le_succ_of_le h2⟩
      refine ⟨⟨hA_mem, hne⟩, ?_⟩
      rw [Set.mem_preimage, hθ, noReturnHalfEvent, Set.mem_ofPred_eq]
      intro i hi1 hi_lt; simp only [shift_iterate_apply, zero_add]
      exact (hs (k + 1) ⟨by omega, le_rfl⟩).2 (i + timeT m (k + 1) s)
        (by omega) (by push_cast; linarith)
    have hsm := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
      (Measure.dirac (0 : ℤ)) (integerWalk p) hτ hA_m (measurableSet_noReturnHalfEvent m)
    rw [← walkLaw0_def, Set.inter_assoc A, Set.inter_self] at hsm
    simp_rw [← walkLaw_def, walkLaw_noReturnHalfEvent p m] at hsm
    rw [lintegral_const, Measure.restrict_apply_univ] at hsm
    have hae : ∀ᵐ s ∂walkLaw0 p,
        s ∈ (⋂ j ∈ Set.Icc 1 (k + 1), gapNoReturnEvent m j) ↔
          s ∈ ((⋂ j ∈ Set.Icc 1 (k + 1), gapNoReturnEvent m j) ∩
            {s | stoppingTimeT m (k + 1) s ≠ ⊤}) := by
      filter_upwards [ae_stoppingTimeT_ne_top hp0 hp1 (ne_of_gt hp) 0 hm (k + 1)] with s hs
      simp [hs]
    calc walkLaw0 p (⋂ j ∈ Set.Icc 1 (k + 1), gapNoReturnEvent m j)
        = walkLaw0 p ((⋂ j ∈ Set.Icc 1 (k + 1), gapNoReturnEvent m j) ∩
            {s | stoppingTimeT m (k + 1) s ≠ ⊤}) := measure_congr hae
      _ ≤ walkLaw0 p ((A ∩ {s | stoppingTimeT m (k + 1) s ≠ ⊤}) ∩
            stoppedValue (fun n ↦ (shift ℤ)^[n]) (stoppingTimeT m (k + 1)) ⁻¹'
              noReturnHalfEvent m) := measure_mono hsub
      _ = walkLaw0 p (noReturnBeforeEvent ⌈(m : ℝ) / 2⌉₊) *
            walkLaw0 p (A ∩ {s | stoppingTimeT m (k + 1) s ≠ ⊤}) := hsm
      _ ≤ walkLaw0 p (noReturnBeforeEvent ⌈(m : ℝ) / 2⌉₊) * walkLaw0 p A :=
            mul_le_mul_right (measure_mono Set.inter_subset_left) _
      _ ≤ walkLaw0 p (noReturnBeforeEvent ⌈(m : ℝ) / 2⌉₊) *
            (walkLaw0 p (noReturnBeforeEvent ⌈(m : ℝ) / 2⌉₊)) ^ k := mul_le_mul_right ih _
      _ = (walkLaw0 p (noReturnBeforeEvent ⌈(m : ℝ) / 2⌉₊)) ^ (k + 1) := by rw [pow_succ']

/-- **Theorem 1.2 Upper Bound Step** (`Hu-Song-Zhou-11-4.tex:620-627`):
$\mathbf{P}(\{\mathcal{G}_m > I_m\} \cap K_m) \le
\bigl((1 - 2q) + (4pq)^{m/4} / (1 - \sqrt{4pq})\bigr)^{I_m} \le C m^{-(1 + \epsilon)}
\le C m^{-(1 + \epsilon / 2)}$. -/
theorem prob_maxFavAtLevel_gt_inter_eventK_le {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' < 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ C > 0, ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      (walkLaw0 p).real
          ({s : ℕ → ℤ | upperThresholdI p ε m < maxFavAtLevel m s} ∩ eventK p ε' m) ≤
        ((1 - 2 * qParam p) +
          (4 * (p : ℝ) * qParam p) ^ ((m : ℝ) / 4) /
            (1 - Real.sqrt (4 * (p : ℝ) * qParam p))) ^ (upperThresholdI p ε m) ∧
      ((1 - 2 * qParam p) +
          (4 * (p : ℝ) * qParam p) ^ ((m : ℝ) / 4) /
            (1 - Real.sqrt (4 * (p : ℝ) * qParam p))) ^ (upperThresholdI p ε m) ≤
        C * (m : ℝ) ^ (-(1 + ε)) ∧
      C * (m : ℝ) ^ (-(1 + ε)) ≤ C * (m : ℝ) ^ (-(1 + ε / 2)) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hγ_pos : 0 < 1 - 2 * qParam p := by
    simpa only [gammaParam_apply, qParam_apply] using gammaParam_pos hp
  have hγ_lt : 1 - 2 * qParam p < 1 := by
    simpa only [gammaParam_apply, qParam_apply] using gammaParam_lt_one hp1
  have h4pq_pos := four_mul_p_mul_qParam_pos hp0 hp1
  have h4pq_lt := four_mul_p_mul_qParam_lt_one (ne_of_gt hp)
  have hden_pos : 0 < 1 - Real.sqrt (4 * (p : ℝ) * qParam p) :=
    sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt h4pq_pos.le h4pq_lt)
  have hθ_pos := thetaParam_pos hp hp1
  obtain ⟨M₁, _, hgap⟩ := timeT_gap_ge_half_on_eventK hp hp1 hε'0 hε'1
  let r4 : ℝ := (4 * (p : ℝ) * qParam p) ^ (1 / 4 : ℝ)
  have hr4_pos : 0 < r4 := Real.rpow_pos_of_pos h4pq_pos _
  have hr4_lt : r4 < 1 := Real.rpow_lt_one h4pq_pos.le h4pq_lt (by norm_num)
  have ht_decay : Tendsto (fun m : ℕ ↦
      ((1 + ε) * thetaParam p / ((1 - 2 * qParam p) * (1 - Real.sqrt (4 * (p : ℝ) * qParam p)))) *
        ((m : ℝ) * r4 ^ m)) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop
        (neg_pos.mpr (Real.log_neg hr4_pos hr4_lt)))).const_mul ((-Real.log r4)⁻¹)
    simp only [mul_zero] at h1
    have h2 : Tendsto (fun m : ℕ ↦ (m : ℝ) * r4 ^ m) atTop (𝓝 0) := h1.congr fun m ↦ by
      simp only [Function.comp_apply, pow_one, neg_mul, neg_neg]
      rw [Real.exp_mul, Real.exp_log hr4_pos, Real.rpow_natCast]
      field_simp [(Real.log_neg hr4_pos hr4_lt).ne]
    simpa only [mul_zero] using h2.const_mul _
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (ht_decay.eventually (gt_mem_nhds zero_lt_one))
  let C : ℝ := Real.exp 1 / (1 - 2 * qParam p)
  have hC_pos : 0 < C := div_pos (Real.exp_pos 1) hγ_pos
  refine ⟨C, hC_pos, max M₁ (max M₂ 1), le_trans (le_max_right M₂ 1) (le_max_right M₁ _),
    fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right M₂ 1) (le_trans (le_max_right M₁ _) hm)
  let I : ℕ := upperThresholdI p ε m
  let a : ℝ := (4 * (p : ℝ) * qParam p) ^ ((m : ℝ) / 4) / (1 - Real.sqrt (4 * (p : ℝ) * qParam p))
  have ha_pos : 0 < a := div_pos (Real.rpow_pos_of_pos h4pq_pos _) hden_pos
  have hae_sub : ({s : ℕ → ℤ | I < maxFavAtLevel m s} ∩ eventK p ε' m) ≤ᵐ[walkLaw0 p]
      (⋂ j ∈ Set.Icc 1 I, gapNoReturnEvent m j) := by
    filter_upwards [ae_nonempty_visitedAtLeastCount_ge hp0 hp1 (ne_of_gt hp) 0] with s hs ⟨hgt, hKm⟩
    have hC := (lt_maxFavAtLevel_iff_mem_eventC_succ hm1
      (hs m hm1 (I + 1)) (hs (m + 1) (by omega) 1)).mp hgt
    simp only [Set.mem_iInter, Set.mem_Icc]
    exact fun j ⟨h1, h2⟩ ↦ hgap m (le_trans (le_max_left _ _) hm) I s
      (hs m hm1 (I + 1)) (hs (m + 1) (by omega) 1) ⟨hC, hKm⟩ j h1 h2
  have hgamma_le : gammaSeq p ⌈(m : ℝ) / 2⌉₊ ≤ (1 - 2 * qParam p) + a := by
    have hsub : noReturnBeforeEvent ⌈(m : ℝ) / 2⌉₊ ⊆
        noReturnEverEvent ∪ {s : ℕ → ℤ | ∃ n : ℕ, (m : ℝ) / 2 ≤ (n : ℝ) ∧ s n = 0} := by
      intro s hs
      rw [noReturnBeforeEvent_def, Set.mem_ofPred_eq] at hs
      by_cases he : s ∈ noReturnEverEvent
      · exact Or.inl he
      · right; simp only [noReturnEverEvent_def, Set.mem_ofPred_eq, not_forall, not_not] at he
        obtain ⟨n, hn1, hsn⟩ := he
        have hle : ⌈(m : ℝ) / 2⌉₊ ≤ n := by by_contra! hlt; exact hs n hn1 hlt hsn
        exact ⟨n, (Nat.le_ceil _).trans (by exact_mod_cast hle), hsn⟩
    have h1 := (measureReal_mono (μ := walkLaw0 p) hsub (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    rw [← gammaSeq_def, prob_noReturnEver_eq_gammaParam hp hp1, gammaParam_apply,
      ← qParam_apply (p : ℝ)] at h1
    exact h1.trans (add_le_add le_rfl (prob_return_after_half_le hp hp1))
  have hpart1 : (walkLaw0 p).real
      ({s : ℕ → ℤ | I < maxFavAtLevel m s} ∩ eventK p ε' m) ≤ ((1 - 2 * qParam p) + a) ^ I := by
    have h1 : (walkLaw0 p).real ({s : ℕ → ℤ | I < maxFavAtLevel m s} ∩ eventK p ε' m) ≤
        (gammaSeq p ⌈(m : ℝ) / 2⌉₊) ^ I := by
      rw [measureReal_def, gammaSeq_def, measureReal_def, ← ENNReal.toReal_pow]
      exact ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top _ _))
        ((measure_mono_ae hae_sub).trans (walkLaw0_iInter_gapNoReturnEvent_le hp hp1 hm1 I))
    have hgs_nn : 0 ≤ gammaSeq p ⌈(m : ℝ) / 2⌉₊ := by
      rw [gammaSeq_def]; exact measureReal_nonneg
    exact h1.trans (pow_le_pow_left₀ hgs_nn hgamma_le I)
  have hpart2 : ((1 - 2 * qParam p) + a) ^ I ≤ C * (m : ℝ) ^ (-(1 + ε)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    have hγ_pow : (1 - 2 * qParam p) ^ I ≤ (1 - 2 * qParam p)⁻¹ * (m : ℝ) ^ (-(1 + ε)) := by
      rw [← Real.rpow_natCast]
      have hsub_lt : (1 + ε) * thetaParam p * Real.log (m : ℝ) - 1 < (I : ℝ) := by
        dsimp only [I]; rw [upperThresholdI_def]; exact Nat.sub_one_lt_floor _
      refine (Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_lt.le hsub_lt.le).trans_eq ?_
      rw [Real.rpow_sub hγ_pos, Real.rpow_one, div_eq_inv_mul,
        Real.rpow_def_of_pos hγ_pos, Real.rpow_def_of_pos hm_pos]
      congr 2; rw [thetaParam_def, gammaParam_apply, qParam_apply]
      calc Real.log (1 - 2 * (1 - (p : ℝ))) *
            ((1 + ε) * (-1 / Real.log (1 - 2 * (1 - (p : ℝ)))) * Real.log (m : ℝ))
          = (Real.log (1 - 2 * (1 - (p : ℝ))) / Real.log (1 - 2 * (1 - (p : ℝ)))) *
              (Real.log (m : ℝ) * -(1 + ε)) := by ring
        _ = Real.log (m : ℝ) * -(1 + ε) := by
            have hneg : Real.log (1 - 2 * (1 - (p : ℝ))) ≠ 0 := by
              rw [← qParam_apply (p : ℝ)]; exact (Real.log_neg hγ_pos hγ_lt).ne
            rw [div_self hneg, one_mul]
    have hI_le : (I : ℝ) ≤ (1 + ε) * thetaParam p * (m : ℝ) := by
      dsimp only [I]; rw [upperThresholdI_def]
      exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos hm_pos).trans (by linarith)) (by positivity))
    have ha_eq : a = r4 ^ m / (1 - Real.sqrt (4 * (p : ℝ) * qParam p)) := by
      dsimp only [a, r4]; congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul h4pq_pos.le]; ring_nf
    have hprod_le : (I : ℝ) * (a / (1 - 2 * qParam p)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right hI_le (div_nonneg ha_pos.le hγ_pos.le)
      have h2 := (hM₂ m (le_trans (le_max_left M₂ 1) (le_trans (le_max_right M₁ _) hm))).le
      have heq : (1 + ε) * thetaParam p * (m : ℝ) *
          (r4 ^ m / (1 - Real.sqrt (4 * (p : ℝ) * qParam p)) / (1 - 2 * qParam p)) =
          ((1 + ε) * thetaParam p / ((1 - 2 * qParam p) *
            (1 - Real.sqrt (4 * (p : ℝ) * qParam p)))) * ((m : ℝ) * r4 ^ m) := by
        field_simp [hγ_pos.ne', hden_pos.ne']
      rw [ha_eq] at h1 ⊢; linarith
    have hsecond : (1 + a / (1 - 2 * qParam p)) ^ I ≤ Real.exp 1 := by
      have h1 : (1 + a / (1 - 2 * qParam p)) ^ I ≤ (Real.exp (a / (1 - 2 * qParam p))) ^ I :=
        pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (a / (1 - 2 * qParam p))]) I
      rw [← Real.exp_nat_mul] at h1; exact h1.trans (Real.exp_le_exp.mpr hprod_le)
    rw [show ((1 - 2 * qParam p) + a) ^ I =
        (1 - 2 * qParam p) ^ I * (1 + a / (1 - 2 * qParam p)) ^ I by
      rw [← mul_pow]; congr 1; field_simp [hγ_pos.ne']]
    exact (mul_le_mul hγ_pow hsecond (by positivity) (by positivity)).trans_eq (by dsimp [C]; ring)
  exact ⟨hpart1, hpart2, mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)) hC_pos.le⟩

/-- **Theorem 1.2 Upper Bound (`G_m ≤ I_m` eventually a.s.)** (`Hu-Song-Zhou-11-4.tex:628-632`). -/
theorem ae_eventually_maxFavAtLevel_le_upperThresholdI {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᵐ s ∂walkLaw0 p, ∀ᶠ m in atTop, maxFavAtLevel m s ≤ upperThresholdI p ε m := by
  obtain ⟨ε', ρ, hε'0, hε'1, hεδ, hρ0, hρδ⟩ := exists_thickPoint_params hp hp1
  obtain ⟨C₁, hC₁_pos, M₁, _, hK_bound⟩ :=
    prob_maxFavAtLevel_gt_inter_eventK_le hp hp1 hε'0 hε'1 hε0
  obtain ⟨C₂, hC₂_pos, hDE_bound⟩ :=
    lem_3_3_prob_iUnion_compl_eventD_inter_eventE_le hp hp1 hε'0 (by linarith) hεδ hρ0 hρδ
  have hlam : 0 < lambdaParam p := lambdaParam_pos hp hp1
  set α : ℝ := min ε' (deltaParam p / ρ)
  have hα_pos : 0 < α := lt_min hε'0 (div_pos (deltaParam_pos hp hp1) hρ0)
  let M₀ : ℕ := max M₁ 1
  have hbound : ∀ m : ℕ, M₀ ≤ m →
      (walkLaw0 p).real {s : ℕ → ℤ | upperThresholdI p ε m < maxFavAtLevel m s} ≤
        C₁ * (m : ℝ) ^ (-(1 + ε)) +
          C₂ * Real.exp (-(α / (4 * lambdaParam p))) ^ m := fun m hm ↦ by
    have hm1 : M₁ ≤ m := le_trans (le_max_left _ _) hm
    let E := {s : ℕ → ℤ | upperThresholdI p ε m < maxFavAtLevel m s}
    have hsplit : E ⊆ (E ∩ eventK p ε' m) ∪ (eventK p ε' m)ᶜ := fun s hs ↦
      (em (s ∈ eventK p ε' m)).elim (fun hK ↦ Or.inl ⟨hs, hK⟩) Or.inr
    have h1 := (measureReal_mono (μ := walkLaw0 p) hsplit (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    have hpart1 : (walkLaw0 p).real (E ∩ eventK p ε' m) ≤ C₁ * (m : ℝ) ^ (-(1 + ε)) :=
      (hK_bound m hm1).1.trans (hK_bound m hm1).2.1
    let N : ℕ := ⌈Real.exp ((m : ℝ) / (4 * lambdaParam p))⌉₊
    have hN_ge : 1 ≤ N := Nat.ceil_pos.mpr (Real.exp_pos _)
    have hK_compl : (eventK p ε' m)ᶜ ⊆
        ⋃ (n : ℕ) (_ : N ≤ n), (eventD p ε' n ∩ eventE p ε' n)ᶜ := fun s hs ↦ by
      simp only [eventK_def, Set.mem_compl_iff, Set.mem_iInter, not_forall] at hs
      obtain ⟨n, hn, hnot⟩ := hs
      exact Set.mem_iUnion₂.mpr ⟨n, Nat.ceil_le.mpr hn, hnot⟩
    have hpart2 : (walkLaw0 p).real (eventK p ε' m)ᶜ ≤
        C₂ * Real.exp (-(α / (4 * lambdaParam p))) ^ m := by
      have h2 := (measureReal_mono (μ := walkLaw0 p) hK_compl (measure_ne_top _ _)).trans
        (hDE_bound N hN_ge)
      have hpow : (N : ℝ) ^ (-α) ≤ Real.exp (-(α / (4 * lambdaParam p))) ^ m := by
        have hle : Real.exp ((m : ℝ) / (4 * lambdaParam p)) ≤ (N : ℝ) := Nat.le_ceil _
        refine (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hle (by linarith)).trans_eq ?_
        rw [← Real.exp_mul, ← Real.exp_nat_mul]; congr 1; ring
      exact h2.trans (mul_le_mul_of_nonneg_left hpow hC₂_pos.le)
    exact h1.trans (add_le_add hpart1 hpart2)
  have hsum_real : Summable fun m : ℕ ↦
      (walkLaw0 p).real {s : ℕ → ℤ | upperThresholdI p ε m < maxFavAtLevel m s} := by
    have hsum1 : Summable fun m : ℕ ↦ C₁ * (m : ℝ) ^ (-(1 + ε)) :=
      (Real.summable_nat_rpow.mpr (by linarith : -(1 + ε) < -1)).mul_left C₁
    have hsum2 : Summable fun m : ℕ ↦ C₂ * Real.exp (-(α / (4 * lambdaParam p))) ^ m :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hα_pos (by positivity))))).mul_left C₂
    rw [← summable_nat_add_iff M₀]
    exact ((summable_nat_add_iff M₀).mpr (hsum1.add hsum2)).of_nonneg_of_le
      (fun _ ↦ measureReal_nonneg) (fun k ↦ hbound (k + M₀) (Nat.le_add_left M₀ k))
  have htsum_ne_top :
      ∑' m : ℕ, walkLaw0 p {s : ℕ → ℤ | upperThresholdI p ε m < maxFavAtLevel m s} ≠ ⊤ := by
    have hconv : ∀ m : ℕ, walkLaw0 p {s : ℕ → ℤ | upperThresholdI p ε m < maxFavAtLevel m s} =
        ENNReal.ofReal ((walkLaw0 p).real
          {s : ℕ → ℤ | upperThresholdI p ε m < maxFavAtLevel m s}) := fun m ↦ by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [hconv]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
    exact ENNReal.ofReal_ne_top
  have hnull := MeasureTheory.measure_limsup_atTop_eq_zero htsum_ne_top
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro s hs
  rw [Set.mem_ofPred_eq, not_eventually] at hs
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    Set.mem_ofPred_eq]
  intro N
  obtain ⟨m, hm, hgt⟩ := (frequently_atTop.mp hs) N
  exact ⟨m, hm, Nat.lt_of_not_le hgt⟩

/-! ### 2. Theorem 1.2 Lower Bound (`Hu-Song-Zhou-11-4.tex:634-714`) -/

private theorem choose_middle_le (n : ℕ) (hn : 1 ≤ n) :
    (n.choose (n / 2) : ℝ) ≤ Real.sqrt 2 * (2 : ℝ) ^ n / Real.sqrt (n : ℝ) := by
  have hcb : ∀ j : ℕ, (j.centralBinom : ℝ) ≤ (4 : ℝ) ^ j / Real.sqrt ((j : ℝ) + 1) := fun j ↦ by
    have h1 : ((j.centralBinom : ℝ) / (4 : ℝ) ^ j) ^ 2 ≤ (1 / Real.sqrt ((j : ℝ) + 1)) ^ 2 := by
      rw [div_pow 1 (Real.sqrt _), one_pow, Real.sq_sqrt (by positivity)]
      exact TauCeti.centralBinom_div_four_pow_sq_le j
    have h2 := (abs_le_of_sq_le_sq' h1 (by positivity)).2
    rwa [div_le_iff₀ (by positivity), one_div_mul_eq_div] at h2
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · have hj1 : 1 ≤ j := by omega
    rw [Nat.mul_div_right j (by omega : 0 < 2), ← Nat.centralBinom_eq_two_mul_choose]
    have hpow : (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by rw [pow_mul]; norm_num
    have hsqrt_2j : Real.sqrt ((2 * j : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt (j : ℝ) := by
      push_cast; rw [Real.sqrt_mul (by norm_num)]
    calc (j.centralBinom : ℝ) ≤ (4 : ℝ) ^ j / Real.sqrt ((j : ℝ) + 1) := hcb j
      _ ≤ (2 : ℝ) ^ (2 * j) / Real.sqrt (j : ℝ) := by
          rw [hpow]; exact div_le_div_of_nonneg_left (by positivity)
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj1)) (Real.sqrt_le_sqrt (by linarith))
      _ = Real.sqrt 2 * (2 : ℝ) ^ (2 * j) / Real.sqrt ((2 * j : ℕ) : ℝ) := by
          rw [hsqrt_2j]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  · rw [show (2 * j + 1) / 2 = j by omega]
    have hch_le : (2 * j + 1).choose j ≤ 2 * j.centralBinom := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · decide
      · rw [Nat.centralBinom_eq_two_mul_choose]
        have hrec : (2 * j + 1).choose j = (2 * j).choose (j - 1) + (2 * j).choose j := by
          have := Nat.choose_succ_succ (2 * j) (j - 1); simpa [Nat.sub_add_cancel hj] using this
        have hmid := Nat.choose_le_middle (j - 1) (2 * j)
        rw [Nat.mul_div_right j (by omega : 0 < 2)] at hmid; omega
    have hpow : 2 * (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j + 1) := by rw [pow_succ', pow_mul]; norm_num
    have hsq_le : Real.sqrt ((2 * j + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt ((j : ℝ) + 1) := by
      rw [← Real.sqrt_mul (by norm_num)]; apply Real.sqrt_le_sqrt; push_cast; linarith
    have h1 : ((2 * j + 1).choose j : ℝ) ≤ (2 : ℝ) ^ (2 * j + 1) / Real.sqrt ((j : ℝ) + 1) := by
      have h' : ((2 * j + 1).choose j : ℝ) ≤ 2 * ((4 : ℝ) ^ j / Real.sqrt ((j : ℝ) + 1)) :=
        calc ((2 * j + 1).choose j : ℝ)
            ≤ ((2 * j.centralBinom : ℕ) : ℝ) := Nat.cast_le.mpr hch_le
          _ = 2 * (j.centralBinom : ℝ) := by push_cast; ring
          _ ≤ 2 * ((4 : ℝ) ^ j / Real.sqrt ((j : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (hcb j) (by norm_num)
      rw [← hpow]; linarith [mul_div_assoc (2 : ℝ) ((4 : ℝ) ^ j) (Real.sqrt ((j : ℝ) + 1))]
    refine h1.trans ?_
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * j + 1)]

private theorem prob_walk_neg_le {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (walkLaw0 p).real {s : ℕ → ℤ | s n < 0} ≤
      (Real.sqrt 2 / (1 - Real.sqrt (hParam p))) *
        (4 * (p : ℝ) * qParam p) ^ ((n : ℝ) / 2) / Real.sqrt (n : ℝ) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hq0 : 0 < qParam p := qParam_pos hp1
  have hh_pos : 0 < hParam p := hParam_pos hp0 hp1
  have hsh_lt : Real.sqrt (hParam p) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hh_pos.le (hParam_lt_one hp)
  have h4pq_pos : 0 < 4 * (p : ℝ) * qParam p := four_mul_p_mul_qParam_pos hp0 hp1
  have hae_step : ∀ᵐ s ∂walkLaw0 p, ∀ k : ℕ, -(k : ℤ) ≤ s k ∧ Even ((k : ℤ) + s k) := by
    filter_upwards [ae_init_and_unit_steps_walkLaw p 0] with s ⟨h0, hstep⟩ k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      rcases ih with ⟨hge, ⟨r, hr⟩⟩
      rcases hstep k with h1 | h1
      · exact ⟨by omega, ⟨r + 1, by push_cast; omega⟩⟩
      · exact ⟨by omega, ⟨r, by push_cast; omega⟩⟩
  have hsub_ae : {s : ℕ → ℤ | s n < 0} ≤ᵐ[walkLaw0 p]
      ⋃ z ∈ Finset.Icc 1 n, {s : ℕ → ℤ | s n = -(z : ℤ) ∧ Even ((n : ℤ) + -(z : ℤ))} := by
    filter_upwards [hae_step] with s hs hneg
    rcases hs n with ⟨hge, hev⟩; simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq]
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -s n)
    exact ⟨z, ⟨by omega, by omega⟩, by omega, by rwa [show -(z : ℤ) = s n by omega]⟩
  have hsum_le : (walkLaw0 p).real {s : ℕ → ℤ | s n < 0} ≤
      ∑ z ∈ Finset.Icc 1 n,
        (walkLaw0 p).real {s : ℕ → ℤ | s n = -(z : ℤ) ∧ Even ((n : ℤ) + -(z : ℤ))} := by
    rw [measureReal_def]
    calc (walkLaw0 p {s : ℕ → ℤ | s n < 0}).toReal
        ≤ (walkLaw0 p (⋃ z ∈ Finset.Icc 1 n,
            {s : ℕ → ℤ | s n = -(z : ℤ) ∧ Even ((n : ℤ) + -(z : ℤ))})).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
      _ ≤ (∑ z ∈ Finset.Icc 1 n,
            walkLaw0 p {s : ℕ → ℤ | s n = -(z : ℤ) ∧ Even ((n : ℤ) + -(z : ℤ))}).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
            (measure_biUnion_finset_le _ _)
      _ = ∑ z ∈ Finset.Icc 1 n,
            (walkLaw0 p).real {s : ℕ → ℤ | s n = -(z : ℤ) ∧ Even ((n : ℤ) + -(z : ℤ))} := by
          rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  have hterm : ∀ z ∈ Finset.Icc 1 n,
      (walkLaw0 p).real {s : ℕ → ℤ | s n = -(z : ℤ) ∧ Even ((n : ℤ) + -(z : ℤ))} ≤
        (Real.sqrt 2 / Real.sqrt (n : ℝ)) * (4 * (p : ℝ) * qParam p) ^ ((n : ℝ) / 2) *
          (Real.sqrt (hParam p)) ^ z := by
    intro z hz; rcases Finset.mem_Icc.mp hz with ⟨hz1, hzn⟩
    by_cases hev : Even ((n : ℤ) + -(z : ℤ))
    · have hset : {s : ℕ → ℤ | s n = -(z : ℤ) ∧ Even ((n : ℤ) + -(z : ℤ))} =
          {s : ℕ → ℤ | s n = -(z : ℤ)} := by ext s; simp [hev]
      rw [hset, prob_walk_eq_rpow_of_even p n (-(z : ℤ)) hev (by omega) (by omega)]
      have hch : (n.choose (((n : ℤ) + -(z : ℤ)).toNat / 2) : ℝ) ≤
          Real.sqrt 2 * (2 : ℝ) ^ n / Real.sqrt (n : ℝ) :=
        (Nat.cast_le.mpr (Nat.choose_le_middle _ n)).trans (choose_middle_le n hn)
      have hpow_eq : (2 : ℝ) ^ n * (p : ℝ) ^ (((n : ℝ) + (-(z : ℤ) : ℤ)) / 2) *
          (qParam p) ^ (((n : ℝ) - (-(z : ℤ) : ℤ)) / 2) =
          (4 * (p : ℝ) * qParam p) ^ ((n : ℝ) / 2) * (Real.sqrt (hParam p)) ^ z := by
        have h2n : (2 : ℝ) ^ n = (4 : ℝ) ^ ((n : ℝ) / 2) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
            show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast]
        have hsz : (Real.sqrt (hParam p)) ^ z = (hParam p) ^ ((z : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]; ring_nf
        rw [h2n, hsz, Int.cast_neg, Int.cast_natCast, hParam_apply, ← qParam_apply,
          Real.div_rpow hq0.le hp0.le, Real.mul_rpow (by positivity) hq0.le,
          Real.mul_rpow (by norm_num) hp0.le,
          show ((n : ℝ) + -(z : ℝ)) / 2 = (n : ℝ) / 2 - (z : ℝ) / 2 by ring,
          show ((n : ℝ) - -(z : ℝ)) / 2 = (n : ℝ) / 2 + (z : ℝ) / 2 by ring,
          Real.rpow_sub hp0, Real.rpow_add hq0]
        field_simp [(Real.rpow_pos_of_pos hp0 _).ne']
      calc (n.choose (((n : ℤ) + -(z : ℤ)).toNat / 2) : ℝ) *
            (p : ℝ) ^ (((n : ℝ) + (-(z : ℤ) : ℤ)) / 2) *
            (qParam p) ^ (((n : ℝ) - (-(z : ℤ) : ℤ)) / 2)
          ≤ (Real.sqrt 2 * (2 : ℝ) ^ n / Real.sqrt (n : ℝ)) *
              (p : ℝ) ^ (((n : ℝ) + (-(z : ℤ) : ℤ)) / 2) *
              (qParam p) ^ (((n : ℝ) - (-(z : ℤ) : ℤ)) / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hch (Real.rpow_nonneg hp0.le _))
              (Real.rpow_nonneg hq0.le _)
        _ = (Real.sqrt 2 / Real.sqrt (n : ℝ)) * (4 * (p : ℝ) * qParam p) ^ ((n : ℝ) / 2) *
              (Real.sqrt (hParam p)) ^ z := by
            rw [mul_assoc (Real.sqrt 2 / Real.sqrt (n : ℝ)), ← hpow_eq]; ring
    · have hemp : {s : ℕ → ℤ | s n = -(z : ℤ) ∧ Even ((n : ℤ) + -(z : ℤ))} = ∅ := by
        ext s; simp [hev]
      rw [hemp, measureReal_empty]; positivity
  have hgeom : ∑ z ∈ Finset.Icc 1 n, (Real.sqrt (hParam p)) ^ z ≤
      1 / (1 - Real.sqrt (hParam p)) := by
    have h1 : ∑ z ∈ Finset.Icc 1 n, (Real.sqrt (hParam p)) ^ z ≤
        ∑ z ∈ Finset.range (n + 1), (Real.sqrt (hParam p)) ^ z :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun z hz ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hz).2))
        (fun _ _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) _)
    exact h1.trans (((summable_geometric_of_lt_one (Real.sqrt_nonneg _) hsh_lt).sum_le_tsum
      (Finset.range (n + 1)) (fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) _)).trans_eq
      (by rw [tsum_geometric_of_lt_one (Real.sqrt_nonneg _) hsh_lt, one_div]))
  calc (walkLaw0 p).real {s : ℕ → ℤ | s n < 0}
      ≤ ((Real.sqrt 2 / Real.sqrt (n : ℝ)) * (4 * (p : ℝ) * qParam p) ^ ((n : ℝ) / 2)) *
          ∑ z ∈ Finset.Icc 1 n, (Real.sqrt (hParam p)) ^ z := by
        rw [Finset.mul_sum]; exact hsum_le.trans (Finset.sum_le_sum hterm)
    _ ≤ ((Real.sqrt 2 / Real.sqrt (n : ℝ)) * (4 * (p : ℝ) * qParam p) ^ ((n : ℝ) / 2)) *
          (1 / (1 - Real.sqrt (hParam p))) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (Real.sqrt 2 / (1 - Real.sqrt (hParam p))) *
          (4 * (p : ℝ) * qParam p) ^ ((n : ℝ) / 2) / Real.sqrt (n : ℝ) := by ring

/-- **Equation (4.15)** (`eq:4.15`, `Hu-Song-Zhou-11-4.tex:638-647`):
for $1 / 2 < p < 1$, there exists $C > 0$ such that for all $m \ge 1$,
$\sum_{n \ge m / 2} \mathbf{P}(S_n < 0) \le C (4pq)^{m/4} / \sqrt{m}$. -/
theorem sum_prob_walk_neg_after_half_le {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      ∑' n : {n : ℕ // (m : ℝ) / 2 ≤ (n : ℝ)}, (walkLaw0 p).real {s : ℕ → ℤ | s n.1 < 0} ≤
        C * (4 * (p : ℝ) * qParam p) ^ ((m : ℝ) / 4) / Real.sqrt (m : ℝ) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hsh_lt : Real.sqrt (hParam p) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (hParam_pos hp0 hp1).le (hParam_lt_one hp)
  have h4pq_pos : 0 < 4 * (p : ℝ) * qParam p := four_mul_p_mul_qParam_pos hp0 hp1
  set r : ℝ := Real.sqrt (4 * (p : ℝ) * qParam p)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h4pq_pos
  have hr_lt : r < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h4pq_pos.le (four_mul_p_mul_qParam_lt_one (ne_of_gt hp))
  let C : ℝ := 2 / ((1 - Real.sqrt (hParam p)) * (1 - r))
  refine ⟨C, div_pos (by norm_num) (mul_pos (sub_pos.mpr hsh_lt) (sub_pos.mpr hr_lt)),
    fun m hm ↦ ?_⟩
  let N : ℕ := ⌈(m : ℝ) / 2⌉₊
  have hN_pos : 1 ≤ N := Nat.ceil_pos.mpr (by positivity)
  let e : ℕ ≃ {n : ℕ // (m : ℝ) / 2 ≤ (n : ℝ)} :=
    { toFun := fun k ↦ ⟨N + k, (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right N k)⟩
      invFun := fun n ↦ n.1 - N
      left_inv := fun k ↦ by dsimp; omega
      right_inv := fun n ↦ Subtype.ext (Nat.add_sub_of_le (Nat.ceil_le.mpr n.2)) }
  rw [← e.tsum_eq]
  have hbound : ∀ k : ℕ, (walkLaw0 p).real {s : ℕ → ℤ | s (N + k) < 0} ≤
      (2 / ((1 - Real.sqrt (hParam p)) * Real.sqrt (m : ℝ))) * r ^ (N + k) := fun k ↦ by
    have h1 := prob_walk_neg_le hp hp1 (n := N + k) (by omega)
    have hr_pow : (4 * (p : ℝ) * qParam p) ^ (((N + k : ℕ) : ℝ) / 2) = r ^ (N + k) := by
      dsimp [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h4pq_pos.le]; ring_nf
    have hsqrt_ge : Real.sqrt (m : ℝ) / Real.sqrt 2 ≤ Real.sqrt ((N + k : ℕ) : ℝ) := by
      rw [← Real.sqrt_div (by positivity)]
      exact Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right N k))
    rw [hr_pow] at h1
    refine h1.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_ge).trans
      (le_of_eq ?_))
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(sub_pos.mpr hsh_lt).ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne',
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith
  have hsum_rhs : Summable fun k : ℕ ↦
      (2 / ((1 - Real.sqrt (hParam p)) * Real.sqrt (m : ℝ))) * r ^ (N + k) := by
    simp_rw [pow_add, ← mul_assoc]; exact (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _
  refine ((Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hbound hsum_rhs).tsum_le_tsum
    hbound hsum_rhs).trans ?_
  simp_rw [pow_add, ← mul_assoc]; rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
  have hrN : r ^ N ≤ (4 * (p : ℝ) * qParam p) ^ ((m : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt.le (Nat.le_ceil ((m : ℝ) / 2))
    rw [Real.rpow_natCast] at h1
    rwa [show r ^ ((m : ℝ) / 2) = (4 * (p : ℝ) * qParam p) ^ ((m : ℝ) / 4) by
      dsimp [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h4pq_pos.le]; ring_nf] at h1
  calc (2 / ((1 - Real.sqrt (hParam p)) * Real.sqrt (m : ℝ))) * r ^ N * (1 - r)⁻¹
      = (C / Real.sqrt (m : ℝ)) * r ^ N := by
        dsimp [C]; field_simp [(sub_pos.mpr hsh_lt).ne', (sub_pos.mpr hr_lt).ne',
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne']
    _ ≤ (C / Real.sqrt (m : ℝ)) * (4 * (p : ℝ) * qParam p) ^ ((m : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hrN (by positivity)
    _ = C * (4 * (p : ℝ) * qParam p) ^ ((m : ℝ) / 4) / Real.sqrt (m : ℝ) := by ring

/-- **Equation (4.17)** (`eq:4.17`, `Hu-Song-Zhou-11-4.tex:668-672`). -/
theorem eventA_superset_hittingOffsetH (m : ℕ) {k : ℕ} (hk : 1 < k) :
    {s : ℕ → ℤ | hittingOffsetH {locL m (k - 1) s} (timeT m (k - 1) s + 1) s = ⊤} ∩
      {s : ℕ → ℤ | hittingOffsetH
        (((Finset.Icc 1 (k - 1)).image (fun j ↦ locL m j s) : Finset ℤ) : Set ℤ)
        (timeT m (k - 1) s + ⌈(m : ℝ) / 2⌉₊) s = ⊤} ⊆
      eventA m k := by
  rintro s ⟨h1, h2⟩
  rw [Set.mem_ofPred_eq, hittingOffsetH_eq_top_iff] at h1 h2
  rw [eventA_def, ite_eq_right (by omega), Set.mem_ofPred_eq]
  refine ⟨fun n hn_ge _ j hj1 hj2 heq ↦ ?_, fun n hnk _ heq ↦ h1 n (by omega) heq⟩
  have htk_le : timeT m (k - 1) s ≤ n := by
    exact_mod_cast (by linarith [show (0 : ℝ) ≤ (m : ℝ) / 2 by positivity] :
      (timeT m (k - 1) s : ℝ) ≤ (n : ℝ))
  have hceil : ⌈(m : ℝ) / 2⌉₊ ≤ n - timeT m (k - 1) s :=
    Nat.ceil_le.mpr (by rw [Nat.cast_sub htk_le]; linarith)
  have hmem : locL m j s ∈
      (((Finset.Icc 1 (k - 1)).image (fun i ↦ locL m i s) : Finset ℤ) : Set ℤ) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩, rfl⟩)
  exact h2 n (by omega) (heq ▸ hmem)

/-! #### Level Filtration and Generalized Borel-Cantelli Lower Bound -/

private theorem stoppingTimeT_one_mono {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h : m₁ ≤ m₂) :
    stoppingTimeT m₁ 1 ≤ stoppingTimeT m₂ 1 := by
  classical
  intro s
  cases ht₂ : stoppingTimeT m₂ 1 s with
  | top => exact le_top
  | coe t₂ =>
    have hsucc₂ := stoppingTimeT_succ_of_eq_coe' (m := m₂) (k := 0) (t := 0) (s := s)
      (stoppingTimeT_zero m₂ s)
    rw [ht₂] at hsucc₂
    by_cases hex₂ : ∃ n : ℕ, 0 < n ∧ visitedAtLeastCount s m₂ n = 1
    · rw [dite_eq_left hex₂] at hsucc₂
      have hcnt₂ : visitedAtLeastCount s m₂ t₂ = 1 :=
        (WithTop.coe_inj.mp hsucc₂) ▸ (Nat.find_spec hex₂).2
      obtain ⟨z, hz⟩ := Finset.card_pos.mp
        (by rw [← visitedAtLeastCount_def, hcnt₂]; exact zero_lt_one)
      have hz_m₁ : z ∈ visitedAtLeastFinset s m₁ t₂ :=
        (mem_visitedAtLeastFinset_iff hm₁).mpr
          (le_trans h ((mem_visitedAtLeastFinset_iff (by omega)).mp hz))
      have hpos₁ : 1 ≤ visitedAtLeastCount s m₁ t₂ := by
        rw [visitedAtLeastCount_def]; exact Finset.card_pos.mpr ⟨z, hz_m₁⟩
      have hne₁ : {n : ℕ | 1 ≤ visitedAtLeastCount s m₁ n}.Nonempty := ⟨t₂, hpos₁⟩
      obtain ⟨hval₁, _⟩ := sInf_apply_eq_of_unit_step
        (visitedAtLeastCount_zero s m₁) (fun n ↦ visitedAtLeastCount_succ_le hm₁) hne₁
      set t₁ := sInf {n : ℕ | 1 ≤ visitedAtLeastCount s m₁ n}
      have ht₁_pos : 0 < t₁ := by
        by_contra! h0; have : t₁ = 0 := by omega
        rw [this, visitedAtLeastCount_zero] at hval₁; omega
      have hex₁ : ∃ n : ℕ, 0 < n ∧ visitedAtLeastCount s m₁ n = 1 := ⟨t₁, ht₁_pos, hval₁⟩
      rw [stoppingTimeT_succ_of_eq_coe' (m := m₁) (k := 0) (t := 0) (stoppingTimeT_zero m₁ s),
        dite_eq_left hex₁]
      exact WithTop.coe_le_coe.mpr
        (le_trans (Nat.find_min' hex₁ ⟨ht₁_pos, hval₁⟩) (Nat.sInf_le hpos₁))
    · rw [dite_eq_right hex₂] at hsucc₂; exact absurd hsucc₂ WithTop.coe_ne_top

private theorem stoppingTimeT_mono_k (m : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    stoppingTimeT m k₁ ≤ stoppingTimeT m k₂ := fun s ↦ by
  cases ht : stoppingTimeT m k₂ s with
  | top => exact le_top
  | coe t₂ =>
    obtain ⟨heq₂, hall⟩ :=
      stoppingTimeT_eq_coe_timeT_of_ne_top (by rw [ht]; exact WithTop.coe_ne_top)
    obtain ⟨heq₁, hle⟩ := hall k₁ h
    rw [heq₁, ← ht, heq₂]; exact WithTop.coe_le_coe.mpr hle

/-- The level filtration $\mathcal{F}_m := \mathcal{F}_{T_{m+1}^1}$. -/
def levelFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℤ)) where
  seq m := (isStoppingTime_stoppingTimeT (m + 1) 1).measurableSpace
  mono' _ _ h := (isStoppingTime_stoppingTimeT _ 1).measurableSpace_mono
    (isStoppingTime_stoppingTimeT _ 1) (stoppingTimeT_one_mono (by omega) (Nat.succ_le_succ h))
  le' m := (isStoppingTime_stoppingTimeT (m + 1) 1).measurableSpace_le

private theorem iInter_eventCTilde_from_two_subset_eventC {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {s : ℕ → ℤ} (hne : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty)
    (hne1 : {n : ℕ | 1 ≤ visitedAtLeastCount s (m + 1) n}.Nonempty)
    (hs : s ∈ ⋂ j ∈ Set.Icc 2 k, eventCTilde m j) : s ∈ eventC m k := by
  have hind : ∀ j : ℕ, 1 ≤ j → j ≤ k → maxLocalTime s (timeT m j s) ≤ m ∧
      ∀ z ∈ visitedAtLeastFinset s m (timeT m j s), z ≤ s (timeT m j s) := fun j ↦ by
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hj1
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have hne1' : {n : ℕ | 1 ≤ visitedAtLeastCount s m n}.Nonempty := by
          rcases hne with ⟨N, hN⟩; exact ⟨N, le_trans hk hN⟩
        refine ⟨(maxLocalTime_timeT_one_eq hm hne1').le, fun z hz ↦ ?_⟩
        rw [visitedAtLeastFinset_timeT_eq hm hne1'] at hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
        have hi1 : i = 1 := by omega
        rw [hi1, locL_def]
      · obtain ⟨hmax_j, hsite_j⟩ := ih hj_pos (Nat.le_of_succ_le hj1)
        rcases hne with ⟨N, hN⟩
        obtain ⟨_, hcnt_j, _⟩ :=
          timeT_eq_sInf_and_count_eq hm ⟨N, le_trans (by omega : j ≤ k) hN⟩
        obtain ⟨_, _, hlt_j1⟩ := timeT_eq_sInf_and_count_eq hm ⟨N, le_trans hj1 hN⟩
        set t₀ := timeT m j s; set t₁ := timeT m (j + 1) s
        have ht₀_lt : t₀ < t₁ := timeT_strictMono_of_nonempty hm ⟨N, hN⟩ (Nat.lt_succ_self j) hj1
        have hfin_pred : visitedAtLeastFinset s m (t₁ - 1) = visitedAtLeastFinset s m t₀ := by
          refine (Finset.eq_of_subset_of_card_le (visitedAtLeastFinset_mono (by omega)) ?_).symm
          have h2 := hlt_j1 (t₁ - 1) (by omega)
          rw [← visitedAtLeastCount_def, ← visitedAtLeastCount_def]; omega
        have hCT : ∀ n : ℕ, t₀ < n → n ≤ t₁ → s t₀ < s n := by
          simp only [Set.mem_iInter, Set.mem_Icc, eventCTilde_def, Set.mem_ofPred_eq] at hs
          simpa using hs (j + 1) ⟨by omega, hj1⟩
        have hloc_stay : ∀ z ∈ visitedAtLeastFinset s m t₀, localTime s z t₁ = localTime s z t₀ :=
          fun z hz ↦ by
            have hz_le := hsite_j z hz
            have hstep : ∀ d : ℕ, t₀ + d ≤ t₁ → localTime s z (t₀ + d) = localTime s z t₀ := by
              intro d
              induction d with
              | zero => intro _; simp
              | succ d ihd =>
                intro hd
                have hne_z : s (t₀ + d + 1) ≠ z := by
                  have := hCT (t₀ + d + 1) (by omega) hd; omega
                rw [show t₀ + (d + 1) = (t₀ + d) + 1 by omega, localTime_succ,
                  ite_eq_right hne_z, add_zero, ihd (by omega)]
            simpa [Nat.add_sub_of_le ht₀_lt.le] using hstep (t₁ - t₀) (by omega)
        refine ⟨maxLocalTime_le_iff.mpr fun z ↦ ?_, fun z hz ↦ ?_⟩
        · by_cases hz : z ∈ visitedAtLeastFinset s m t₀
          · rw [hloc_stay z hz]; exact le_trans (localTime_le_maxLocalTime s z t₀) hmax_j
          · have hlt_m : localTime s z (t₁ - 1) < m := by
              by_contra! hge
              exact (hfin_pred.symm ▸ hz) ((mem_visitedAtLeastFinset_iff hm).mpr hge)
            have hsucc := localTime_succ s z (t₁ - 1)
            rw [Nat.sub_add_cancel (by omega : 1 ≤ t₁)] at hsucc; rw [hsucc]; split_ifs <;> omega
        · by_cases hz₀ : z ∈ visitedAtLeastFinset s m t₀
          · exact le_of_lt (lt_of_le_of_lt (hsite_j z hz₀) (hCT t₁ ht₀_lt le_rfl))
          · have hlt_m : localTime s z (t₁ - 1) < m := by
              by_contra! hge
              exact (hfin_pred.symm ▸ hz₀) ((mem_visitedAtLeastFinset_iff hm).mpr hge)
            have hge_m : m ≤ localTime s z t₁ := (mem_visitedAtLeastFinset_iff hm).mp hz
            have hsucc := localTime_succ s z (t₁ - 1)
            rw [Nat.sub_add_cancel (by omega : 1 ≤ t₁)] at hsucc
            have hsz : s t₁ = z := by
              by_contra hne_z; rw [ite_eq_right hne_z, add_zero] at hsucc; omega
            omega
  rw [eventC_def, Set.mem_ofPred_eq]
  have hmax_le := (hind k hk le_rfl).1
  obtain ⟨_, hcnt1, _⟩ := timeT_eq_sInf_and_count_eq (by omega : 1 ≤ m + 1) hne1
  by_contra! hle
  have hcnt_le : 1 ≤ visitedAtLeastCount s (m + 1) (timeT m k s) :=
    hcnt1.symm.le.trans (visitedAtLeastCount_mono s (m + 1) hle)
  have := (visitedAtLeastCount_pos_iff_le_maxLocalTime (by omega : 1 ≤ m + 1)).mp
    (show 0 < visitedAtLeastCount s (m + 1) (timeT m k s) by omega)
  omega

private def eventCFin (m r : ℕ) : Set (ℕ → ℤ) :=
  {s : ℕ → ℤ | stoppingTimeT m r s < stoppingTimeT (m + 1) 1 s} ∩
    {s : ℕ → ℤ | stoppingTimeT (m + 1) 1 s ≠ ⊤}

private theorem measurableSet_eventCFin_levelFiltration (m r : ℕ) :
    MeasurableSet[levelFiltration m] (eventCFin m r) :=
  measurableSet_stoppingTimeT_of_eqOn_Iic (m + 1) 1
    {s | stoppingTimeT m r s < stoppingTimeT (m + 1) 1 s} fun N u v huv hstu hu ↦ by
      rw [Set.mem_ofPred_eq] at hu ⊢
      have hst_v : stoppingTimeT (m + 1) 1 v = (N : WithTop ℕ) :=
        (stoppingTimeT_eq_of_eqOn_Iic' huv hstu.le).symm.trans hstu
      have hle_u : stoppingTimeT m r u ≤ (N : WithTop ℕ) := (hstu ▸ hu).le
      rw [hst_v, ← stoppingTimeT_eq_of_eqOn_Iic' huv hle_u]; rwa [hstu] at hu

private theorem walkLaw_escapeRightEvent' {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (z : ℤ) :
    walkLaw p z {w : ℕ → ℤ | ∀ n : ℕ, 1 ≤ n → w 0 < w n} =
      ENNReal.ofReal (1 - 2 * qParam p) := by
  have hEm : MeasurableSet {w : ℕ → ℤ | ∀ n : ℕ, 1 ≤ n → w 0 < w n} := by
    rw [show {w : ℕ → ℤ | ∀ n : ℕ, 1 ≤ n → w 0 < w n} =
      ⋂ (n : ℕ) (_ : 1 ≤ n), {w : ℕ → ℤ | w 0 < w n} by ext w; simp]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      Filtration.piLE.le n _ (measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ hs ↦ by
        simp [hs 0 (Nat.zero_le n), hs n le_rfl])
  have hlaw : walkLaw p z = (walkLaw0 p).map (fun w n ↦ w n + z) := by
    simpa only [walkLaw0_apply, zero_add] using (walkLaw_map_add p 0 z).symm
  rw [hlaw, Measure.map_apply (by fun_prop) hEm]
  have h0 : ∀ᵐ w ∂walkLaw0 p, w 0 = 0 := by
    rw [walkLaw0_def]; exact markovChainLaw_dirac_ae_apply_zero (integerWalk p) 0
  have hae : ((fun w n ↦ w n + z) ⁻¹' {w : ℕ → ℤ | ∀ n : ℕ, 1 ≤ n → w 0 < w n}) =ᵐ[walkLaw0 p]
      {w : ℕ → ℤ | ∀ n : ℕ, 1 ≤ n → 0 < w n} := by
    filter_upwards [h0] with w hw0
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hw0, zero_add]
    exact forall_congr' fun n ↦ imp_congr_right fun _ ↦
      ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [measure_congr hae, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    prob_pos_after_zero_eq_gammaParam hp hp1, gammaParam_apply, qParam_apply]

private theorem walkLaw0_inter_eventCFin_ge {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {m : ℕ} (hm : 1 ≤ m) (r : ℕ) {A : Set (ℕ → ℤ)}
    (hA : MeasurableSet[(isStoppingTime_stoppingTimeT m 1).measurableSpace] A) :
    (1 - 2 * qParam p) ^ r * (walkLaw0 p).real A ≤ (walkLaw0 p).real (A ∩ eventCFin m r) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hγ_pos : 0 < 1 - 2 * qParam p := by
    simpa only [gammaParam_apply, qParam_apply] using gammaParam_pos hp
  have hEm : MeasurableSet {w : ℕ → ℤ | ∀ n : ℕ, 1 ≤ n → w 0 < w n} := by
    rw [show {w : ℕ → ℤ | ∀ n : ℕ, 1 ≤ n → w 0 < w n} =
      ⋂ (n : ℕ) (_ : 1 ≤ n), {w : ℕ → ℤ | w 0 < w n} by ext w; simp]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      Filtration.piLE.le n _ (measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ hs ↦ by
        simp [hs 0 (Nat.zero_le n), hs n le_rfl])
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [pow_zero, one_mul]
    have hae : A ≤ᵐ[walkLaw0 p] (A ∩ eventCFin m 0) := by
      filter_upwards [ae_stoppingTimeT_eq_coe_timeT hp0 hp1 (ne_of_gt hp) 0,
        ae_nonempty_visitedAtLeastCount_ge hp0 hp1 (ne_of_gt hp) 0] with s hst hne hsA
      refine ⟨hsA, ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, stoppingTimeT_zero, hst (m + 1) (by omega) 1]
        exact WithTop.coe_lt_coe.mpr
          (visitedAtLeastFinset_timeT_step (by omega : 1 ≤ m + 1)
            (hne (m + 1) (by omega) 1) le_rfl le_rfl).1
      · rw [Set.mem_ofPred_eq, hst (m + 1) (by omega) 1]; exact WithTop.coe_ne_top
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)
  · suffices h_enn : ∀ d : ℕ, ENNReal.ofReal ((1 - 2 * qParam p) ^ d) * walkLaw0 p A ≤
        walkLaw0 p (A ∩ ⋂ j ∈ Set.Icc 2 (d + 1), eventCTilde m j) by
      have hae_sub :
          (A ∩ ⋂ j ∈ Set.Icc 2 r, eventCTilde m j) ≤ᵐ[walkLaw0 p] (A ∩ eventCFin m r) := by
        filter_upwards [ae_stoppingTimeT_eq_coe_timeT hp0 hp1 (ne_of_gt hp) 0,
          ae_nonempty_visitedAtLeastCount_ge hp0 hp1 (ne_of_gt hp) 0] with s hst hne ⟨hsA, hsCT⟩
        have hC := iInter_eventCTilde_from_two_subset_eventC hm hr (hne m hm r)
          (hne (m + 1) (by omega) 1) hsCT
        refine ⟨hsA, ?_, ?_⟩
        · rw [Set.mem_ofPred_eq, hst m hm r, hst (m + 1) (by omega) 1]
          rw [eventC_def, Set.mem_ofPred_eq] at hC
          exact WithTop.coe_lt_coe.mpr hC
        · rw [Set.mem_ofPred_eq, hst (m + 1) (by omega) 1]; exact WithTop.coe_ne_top
      have h1 : ENNReal.ofReal ((1 - 2 * qParam p) ^ (r - 1)) * walkLaw0 p A ≤
          walkLaw0 p (A ∩ eventCFin m r) := by
        have h0 := h_enn (r - 1); rw [Nat.sub_add_cancel hr] at h0
        exact h0.trans (measure_mono_ae hae_sub)
      have hreal := ENNReal.toReal_mono (measure_ne_top (walkLaw0 p) _) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hγ_pos.le _), ← measureReal_def,
        ← measureReal_def] at hreal
      have hpow_le : (1 - 2 * qParam p) ^ r ≤ (1 - 2 * qParam p) ^ (r - 1) := by
        rw [show r = (r - 1) + 1 by omega, pow_succ]
        have hγ_le1 : 1 - 2 * qParam p ≤ 1 := by
          simpa only [gammaParam_apply, qParam_apply] using (gammaParam_lt_one hp1).le
        exact mul_le_of_le_one_right (pow_nonneg hγ_pos.le _) hγ_le1
      exact (mul_le_mul_of_nonneg_right hpow_le measureReal_nonneg).trans hreal
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      let B_d := ⋂ j ∈ Set.Icc 2 (d + 1), eventCTilde m j
      have hτ := isStoppingTime_stoppingTimeT m (d + 1)
      have hA_d : MeasurableSet[hτ.measurableSpace] A :=
        (isStoppingTime_stoppingTimeT m 1).measurableSpace_mono hτ
          (stoppingTimeT_mono_k m (by omega : 1 ≤ d + 1)) _ hA
      have hB_m : MeasurableSet[hτ.measurableSpace] (B_d ∩ {s | stoppingTimeT m (d + 1) s ≠ ⊤}) :=
        measurableSet_stoppingTimeT_of_eqOn_Iic m (d + 1) B_d fun N u v huv hstu hu ↦ by
          have htimes := timeT_eq_of_eqOn_Iic_of_le' huv hstu.le
          simp only [B_d, eventCTilde_def, Set.mem_iInter, Set.mem_Icc, Set.mem_ofPred_eq] at hu ⊢
          intro j ⟨hj2, hjk⟩ n hn1 hn2
          obtain ⟨htj_eq, htj_le⟩ := htimes j hjk
          obtain ⟨htj1_eq, htj1_le⟩ := htimes (j - 1) (by omega)
          rw [← huv (timeT m (j - 1) v) (htj1_eq ▸ htj1_le),
            ← huv n (le_trans hn2 (htj_eq ▸ htj_le)), ← htj1_eq]
          exact hu j ⟨hj2, hjk⟩ n (htj1_eq.symm ▸ hn1) (htj_eq.symm ▸ hn2)
      have hAB_m : MeasurableSet[hτ.measurableSpace]
          ((A ∩ B_d) ∩ {s | stoppingTimeT m (d + 1) s ≠ ⊤}) := by
        rw [Set.inter_assoc]; exact hA_d.inter hB_m
      have hsub : ((A ∩ B_d) ∩ {s | stoppingTimeT m (d + 1) s ≠ ⊤}) ∩
          stoppedValue (fun n ↦ (shift ℤ)^[n]) (stoppingTimeT m (d + 1)) ⁻¹'
            {w : ℕ → ℤ | ∀ n : ℕ, 1 ≤ n → w 0 < w n} ⊆
          A ∩ ⋂ j ∈ Set.Icc 2 (d + 2), eventCTilde m j := by
        rintro s ⟨⟨⟨hsA, hsB⟩, hne⟩, hshift⟩
        obtain ⟨hτ_eq, _⟩ := stoppingTimeT_eq_coe_timeT_of_ne_top hne
        have hθ : stoppedValue (fun n ↦ (shift ℤ)^[n]) (stoppingTimeT m (d + 1)) s =
            (shift ℤ)^[timeT m (d + 1) s] s := stoppedValue_of_eq hτ_eq
        rw [Set.mem_preimage, hθ, Set.mem_ofPred_eq] at hshift
        simp only [shift_iterate_apply, zero_add] at hshift
        refine ⟨hsA, ?_⟩
        simp only [Set.mem_iInter, Set.mem_Icc]
        intro j ⟨hj2, hjd⟩
        rcases eq_or_lt_of_le hjd with rfl | hlt
        · rw [eventCTilde_def, Set.mem_ofPred_eq, show d + 2 - 1 = d + 1 by omega]
          intro n hnk _
          simpa [Nat.sub_add_cancel hnk.le] using hshift (n - timeT m (d + 1) s) (by omega)
        · simp only [B_d, Set.mem_iInter, Set.mem_Icc] at hsB
          exact hsB j ⟨hj2, Nat.le_of_lt_succ hlt⟩
      have hsm := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
        (Measure.dirac (0 : ℤ)) (integerWalk p) hτ hAB_m hEm
      rw [← walkLaw0_def, Set.inter_assoc (A ∩ B_d), Set.inter_self] at hsm
      simp_rw [← walkLaw_def, walkLaw_escapeRightEvent' hp hp1] at hsm
      rw [lintegral_const, Measure.restrict_apply_univ] at hsm
      have hae_fin : ∀ᵐ s ∂walkLaw0 p,
          s ∈ (A ∩ B_d : Set (ℕ → ℤ)) ↔
            s ∈ ((A ∩ B_d) ∩ {s | stoppingTimeT m (d + 1) s ≠ ⊤}) := by
        filter_upwards [ae_stoppingTimeT_ne_top hp0 hp1 (ne_of_gt hp) 0 hm (d + 1)] with s hs
        simp [hs]
      rw [← measure_congr hae_fin] at hsm
      calc ENNReal.ofReal ((1 - 2 * qParam p) ^ (d + 1)) * walkLaw0 p A
          = ENNReal.ofReal (1 - 2 * qParam p) *
              (ENNReal.ofReal ((1 - 2 * qParam p) ^ d) * walkLaw0 p A) := by
            rw [pow_succ', ENNReal.ofReal_mul hγ_pos.le, mul_assoc]
        _ ≤ ENNReal.ofReal (1 - 2 * qParam p) * walkLaw0 p (A ∩ B_d) := mul_le_mul_right ih _
        _ = walkLaw0 p (((A ∩ B_d) ∩ {s | stoppingTimeT m (d + 1) s ≠ ⊤}) ∩
              stoppedValue (fun n ↦ (shift ℤ)^[n]) (stoppingTimeT m (d + 1)) ⁻¹'
                {w : ℕ → ℤ | ∀ n : ℕ, 1 ≤ n → w 0 < w n}) := hsm.symm
        _ ≤ walkLaw0 p (A ∩ ⋂ j ∈ Set.Icc 2 (d + 2), eventCTilde m j) := measure_mono hsub

private theorem ae_le_condExp_eventCFin {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ∀ᵐ s ∂walkLaw0 p, (1 - 2 * qParam p) ^ r ≤
      ((walkLaw0 p)[(eventCFin m r).indicator (1 : (ℕ → ℤ) → ℝ) |
        (isStoppingTime_stoppingTimeT m 1).measurableSpace]) s := by
  have hE : MeasurableSet (eventCFin m r) :=
    levelFiltration.le m _ (measurableSet_eventCFin_levelFiltration m r)
  have hm₀ : (isStoppingTime_stoppingTimeT m 1).measurableSpace ≤ MeasurableSpace.pi :=
    (isStoppingTime_stoppingTimeT m 1).measurableSpace_le
  let c : ℝ := (1 - 2 * qParam p) ^ r
  let f : (ℕ → ℤ) → ℝ := (walkLaw0 p)[(eventCFin m r).indicator (1 : (ℕ → ℤ) → ℝ) |
    (isStoppingTime_stoppingTimeT m 1).measurableSpace]
  let A : Set (ℕ → ℤ) := f ⁻¹' Set.Iio c
  have hA : MeasurableSet[(isStoppingTime_stoppingTimeT m 1).measurableSpace] A :=
    stronglyMeasurable_condExp.measurable measurableSet_Iio
  have hA_full : MeasurableSet A := hm₀ _ hA
  have hset_f : ∫ s in A, f s ∂walkLaw0 p = (walkLaw0 p).real (A ∩ eventCFin m r) := by
    have hint : Integrable ((eventCFin m r).indicator (1 : (ℕ → ℤ) → ℝ)) (walkLaw0 p) :=
      (integrable_const (1 : ℝ)).indicator hE
    dsimp only [f]
    rw [setIntegral_condExp hm₀ hint hA,
      ← integral_indicator hA_full, Set.indicator_indicator,
      integral_indicator_one (hA_full.inter hE)]
  have hdiff_le : ∫ s in A, (c - f s) ∂walkLaw0 p ≤ 0 := by
    rw [integral_sub (integrable_const c).integrableOn integrable_condExp.integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm, hset_f]
    linarith [walkLaw0_inter_eventCFin_ge hp hp1 hm r hA]
  have hpos_ae : ∀ᵐ s ∂(walkLaw0 p).restrict A, 0 < c - f s := by
    filter_upwards [ae_restrict_mem hA_full] with s hs; exact sub_pos.mpr hs
  have hA_null : walkLaw0 p A = 0 := by
    by_contra hne
    have hpos_int : 0 < ∫ s in A, (c - f s) ∂walkLaw0 p :=
      (setIntegral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le)
        ((integrable_const c).sub integrable_condExp).integrableOn).mpr (by
        have hsub : A ⊆ Function.support (fun s ↦ c - f s) ∩ A := fun s hs ↦
          ⟨Function.mem_support.mpr (sub_pos.mpr hs).ne', hs⟩
        exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) (measure_mono hsub))
    linarith
  rw [ae_iff]
  have hset : {a : ℕ → ℤ | ¬ c ≤ f a} = A := by ext s; simp [A, f, c, not_le]
  exact hset.symm ▸ hA_null

/-- **Theorem 1.2 Lower Bound (`C_m^{J_m}` i.o.)** (`Hu-Song-Zhou-11-4.tex:695-714`). -/
theorem ae_frequently_eventC_lowerThresholdJ {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᵐ s ∂walkLaw0 p, ∃ᶠ m in atTop, s ∈ eventC m (lowerThresholdJ p ε m) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hγ_pos : 0 < 1 - 2 * qParam p := by
    simpa only [gammaParam_apply, qParam_apply] using gammaParam_pos hp
  have hγ_lt : 1 - 2 * qParam p < 1 := by
    simpa only [gammaParam_apply, qParam_apply] using gammaParam_lt_one hp1
  let S : ℕ → Set (ℕ → ℤ)
    | 0 => ∅
    | k + 1 => eventCFin (k + 1) (lowerThresholdJ p ε (k + 1))
  have hS_meas : ∀ n : ℕ, MeasurableSet[levelFiltration n] (S n) := fun n ↦ by
    cases n with
    | zero => exact @MeasurableSet.empty _ (levelFiltration 0)
    | succ k => exact measurableSet_eventCFin_levelFiltration (k + 1) (lowerThresholdJ p ε (k + 1))
  have hcond_all : ∀ᵐ s ∂walkLaw0 p, ∀ k : ℕ, (1 / ((k + 1 : ℕ) : ℝ)) ≤
      ((walkLaw0 p)[(S (k + 1)).indicator (1 : (ℕ → ℤ) → ℝ) | levelFiltration k]) s := by
    rw [ae_all_iff]; intro k
    filter_upwards [ae_le_condExp_eventCFin hp hp1 (m := k + 1) (by omega)
      (lowerThresholdJ p ε (k + 1))] with s hs
    refine le_trans ?_ hs
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hJ_le : (lowerThresholdJ p ε (k + 1) : ℝ) ≤
        (1 - ε) * thetaParam p * Real.log ((k + 1 : ℕ) : ℝ) := by
      rw [lowerThresholdJ_def]
      exact Nat.floor_le
        (mul_nonneg (mul_nonneg (by linarith) (thetaParam_pos hp hp1).le) (Real.log_nonneg hk1))
    have hpow_ge : ((k + 1 : ℕ) : ℝ) ^ (-(1 - ε)) ≤
        (1 - 2 * qParam p) ^ (lowerThresholdJ p ε (k + 1)) := by
      rw [← Real.rpow_natCast]
      refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_lt.le hJ_le)
      rw [Real.rpow_def_of_pos hk_pos, Real.rpow_def_of_pos hγ_pos]; congr 1
      have hne := (Real.log_neg hγ_pos hγ_lt).ne
      rw [thetaParam_def, gammaParam_apply, qParam_apply]
      rw [show (1 - 2 * (1 - (p : ℝ))) = 1 - 2 * qParam p by rw [qParam_apply]]
      field_simp [hne]
    have h1 : (1 / ((k + 1 : ℕ) : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) ^ (-(1 - ε)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    exact h1.trans hpow_ge
  have hbc := MeasureTheory.ae_mem_limsup_atTop_iff (ℱ := levelFiltration) (walkLaw0 p) hS_meas
  filter_upwards [hbc, hcond_all, ae_stoppingTimeT_eq_coe_timeT hp0 hp1 (ne_of_gt hp) 0] with
      s hiff hcond hst
  have hlim : s ∈ limsup S atTop := hiff.mpr (tendsto_atTop_mono
    (fun n ↦ Finset.sum_le_sum fun k _ ↦ by
      have := hcond k; simpa [Nat.cast_add, Nat.cast_one] using this)
    Real.tendsto_sum_range_one_div_nat_succ_atTop)
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hlim; rw [frequently_atTop]; intro N
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hlim
  obtain ⟨m, hm_ge, hmS⟩ := hlim (max N 1)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (le_max_right N 1) hm_ge)
  refine ⟨k + 1, le_trans (le_max_left N 1) hm_ge, ?_⟩
  have hlt := hmS.1
  rw [Set.mem_ofPred_eq, hst (k + 1) (by omega) (lowerThresholdJ p ε (k + 1)),
    hst (k + 2) (by omega) 1] at hlt
  rw [eventC_def, Set.mem_ofPred_eq]
  exact WithTop.coe_lt_coe.mp hlt

/-- **Theorem 1.2 Lower Bound (`B_m^{J_m}` i.o.)** (`Hu-Song-Zhou-11-4.tex:707-710`). -/
theorem ae_frequently_eventB_lowerThresholdJ {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᵐ s ∂walkLaw0 p, ∃ᶠ m in atTop, s ∈ eventB m (lowerThresholdJ p ε m) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  filter_upwards [ae_frequently_eventC_lowerThresholdJ hp hp1 hε0 hε1,
    ae_nonempty_visitedAtLeastCount_ge hp0 hp1 (ne_of_gt hp) 0] with s hfreq hne
  rw [frequently_atTop] at hfreq ⊢; intro N
  obtain ⟨m, hm_ge, hmC⟩ := hfreq (max N 1)
  have hm1 : 1 ≤ m := le_trans (le_max_right N 1) hm_ge
  refine ⟨m, le_trans (le_max_left N 1) hm_ge, ?_⟩
  rcases Nat.eq_zero_or_pos (lowerThresholdJ p ε m) with hJ0 | hJpos
  · rw [hJ0]; simp only [eventB_def, Set.mem_iInter, Set.mem_Icc]; intro j ⟨h1, h2⟩; omega
  · exact (eventC_subset_eventB_inter_eventBTilde hm1 hJpos
      (hne m hm1 (lowerThresholdJ p ε m)) (hne (m + 1) (by omega) 1) hmC).1

/-- **Theorem 1.2 Lower Bound (`J_m ≤ G_m` i.o.)** (`Hu-Song-Zhou-11-4.tex:710-714`). -/
theorem ae_frequently_lowerThresholdJ_le_maxFavAtLevel {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᵐ s ∂walkLaw0 p, ∃ᶠ m in atTop, lowerThresholdJ p ε m ≤ maxFavAtLevel m s := by
  have hp0 : 0 < (p : ℝ) := by linarith
  filter_upwards [ae_frequently_eventC_lowerThresholdJ hp hp1 hε0 hε1,
    ae_nonempty_visitedAtLeastCount_ge hp0 hp1 (ne_of_gt hp) 0] with s hfreq hne
  rw [frequently_atTop] at hfreq ⊢; intro N
  obtain ⟨m, hm_ge, hmC⟩ := hfreq (max N 1)
  have hm1 : 1 ≤ m := le_trans (le_max_right N 1) hm_ge
  exact ⟨m, le_trans (le_max_left N 1) hm_ge,
    (le_maxFavAtLevel_iff_mem_eventC hm1 (hne m hm1 (lowerThresholdJ p ε m))
      (hne (m + 1) (by omega) 1)).mpr hmC⟩

end Papers.arxiv_2511_02316
