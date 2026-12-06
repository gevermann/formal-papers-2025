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

public import Papers.arxiv_2511_02316.FavoriteSitesIO
public import Papers.arxiv_2511_02316.Preliminaries
public import Papers.arxiv_2511_02316.ThickPoints

/-!
# Level Events, Sharp Equations (2.7)/(4.8), and Lemma 3.4

Formalizes the level-event decompositions (Equations (2.6), (2.7), (4.7), (4.8)), the
counterexample and sharp endpoint repair for Equations (2.7) and (4.8), and Lemma 3.4 (`lem:4.2`)
from Sections 2–3 of Guangshuo Zhou, Zechun Hu, and Renming Song, *Favorite sites of
one-dimensional asymmetric simple random walk* (`arXiv:2511.02316v1`).

Under the literal open right endpoint in $\widetilde{A}_m^k$ (`eventATilde`,
`Hu-Song-Zhou-11-4.tex:249`), the reverse inclusion $B_m^k \cap \widetilde{B}_m^k \subseteq C_m^k$
fails with positive probability when $T_{m+1}^1 < T_m^{k-1} + m / 2$ (disproved in
`prob_eventB_inter_eventBTilde_sdiff_eventC_pos` and
`exists_not_mem_eventC_of_mem_eventB_inter_eventBTilde`). Closing the right endpoint at
$T_m^k \wedge T_{m+1}^1$ (`eventATildeClosed`, `eventBTildeClosed`) restores the exact identities
`mem_eventC_succ_iff` and `mem_eventC_iff_mem_eventB_and_eventBTildeClosed`, while Lemma 3.4
(`lem_3_4_eventually_eventC_iff_eventB_ae`) holds verbatim for `eventB` and `eventC`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_02316

/-! ### 1. Stopping-Time Identities and Equations (2.6), (2.7), (4.7), (4.8) -/

/-- For $m \ge 1$, $T_m^0 < T_m^1 < \cdots < T_m^k$ are strictly increasing when finite. -/
theorem timeT_strictMono_of_nonempty {s : ℕ → ℤ} {m k : ℕ} (hm : 1 ≤ m)
    (hne : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty) {j₁ j₂ : ℕ}
    (hj : j₁ < j₂) (hj₂ : j₂ ≤ k) : timeT m j₁ s < timeT m j₂ s := by
  rcases hne with ⟨N, hN⟩
  obtain ⟨_, hcnt₁, _⟩ := timeT_eq_sInf_and_count_eq hm ⟨N, le_trans (by omega : j₁ ≤ k) hN⟩
  obtain ⟨_, hcnt₂, _⟩ := timeT_eq_sInf_and_count_eq hm ⟨N, le_trans hj₂ hN⟩
  by_contra! hle; have := visitedAtLeastCount_mono s m hle; omega

theorem visitedAtLeastFinset_timeT_step {s : ℕ → ℤ} {m k : ℕ} (hm : 1 ≤ m)
    (hne : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    1 ≤ timeT m j s ∧ visitedAtLeastCount s m (timeT m j s - 1) = j - 1 ∧
      locL m j s ∉ visitedAtLeastFinset s m (timeT m j s - 1) ∧
      localTime s (locL m j s) (timeT m j s) = m ∧
      visitedAtLeastFinset s m (timeT m j s) =
        insert (locL m j s) (visitedAtLeastFinset s m (timeT m j s - 1)) := by
  rcases hne with ⟨N, hN⟩
  obtain ⟨_, hcnt_j, hlt_j⟩ := timeT_eq_sInf_and_count_eq hm ⟨N, le_trans hjk hN⟩
  set t := timeT m j s
  have ht_pos : 1 ≤ t := by
    by_contra! ht0; rw [show t = 0 by omega, visitedAtLeastCount_zero] at hcnt_j; omega
  have hprev_lt : visitedAtLeastCount s m (t - 1) < j := hlt_j (t - 1) (by omega)
  have hstep_le : visitedAtLeastCount s m t ≤ visitedAtLeastCount s m (t - 1) + 1 := by
    simpa [Nat.sub_add_cancel ht_pos] using visitedAtLeastCount_succ_le (s := s) (n := t - 1) hm
  have hfin_succ := visitedAtLeastFinset_succ (s := s) (n := t - 1) hm
  rw [Nat.sub_add_cancel ht_pos] at hfin_succ
  have hloc_ge : m ≤ localTime s (s t) t := by
    by_contra! hlt; rw [ite_eq_right (not_le_of_gt hlt)] at hfin_succ
    have : visitedAtLeastCount s m t = visitedAtLeastCount s m (t - 1) := by
      rw [visitedAtLeastCount_def, visitedAtLeastCount_def]
      exact congrArg Finset.card hfin_succ
    omega
  rw [ite_eq_left hloc_ge] at hfin_succ
  have hnotMem : s t ∉ visitedAtLeastFinset s m (t - 1) := fun hmem ↦ by
    rw [Finset.insert_eq_of_mem hmem] at hfin_succ
    have : visitedAtLeastCount s m t = visitedAtLeastCount s m (t - 1) := by
      rw [visitedAtLeastCount_def, visitedAtLeastCount_def]
      exact congrArg Finset.card hfin_succ
    omega
  have hloc_prev_lt : localTime s (s t) (t - 1) < m := by
    by_contra! hge; exact hnotMem ((mem_visitedAtLeastFinset_iff hm).mpr hge)
  have hloc_succ := localTime_succ s (s t) (t - 1)
  rw [Nat.sub_add_cancel ht_pos, ite_eq_left rfl] at hloc_succ
  rw [locL_def]
  exact ⟨ht_pos, by omega, hnotMem, by change localTime s (s t) t = m; omega, hfin_succ⟩

theorem localTime_locL_eq_of_nonempty {s : ℕ → ℤ} {m k : ℕ} (hm : 1 ≤ m)
    (hne : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    localTime s (locL m j s) (timeT m j s) = m :=
  (visitedAtLeastFinset_timeT_step hm hne hj1 hjk).2.2.2.1

/-- At time $T_m^k$ ($m \ge 1$), the sites with local time $\ge m$ are $\{L_m^1, \dots, L_m^k\}$. -/
theorem visitedAtLeastFinset_timeT_eq {s : ℕ → ℤ} {m : ℕ} (hm : 1 ≤ m) :
    ∀ {k : ℕ}, {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty →
      visitedAtLeastFinset s m (timeT m k s) = (Finset.Icc 1 k).image (fun j ↦ locL m j s)
  | 0, _ => by simp [timeT_zero]
  | k + 1, hne => by
    have hne_k : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty :=
      let ⟨N, hN⟩ := hne; ⟨N, le_trans (Nat.le_succ k) hN⟩
    obtain ⟨_, hprev_cnt, _, _, hfin_ins⟩ :=
      visitedAtLeastFinset_timeT_step hm hne (by omega : 1 ≤ k + 1) le_rfl
    obtain ⟨_, hcnt_k, _⟩ := timeT_eq_sInf_and_count_eq hm hne_k
    have hlt_k : timeT m k s < timeT m (k + 1) s :=
      timeT_strictMono_of_nonempty hm hne (Nat.lt_succ_self k) le_rfl
    have hpred_eq : visitedAtLeastFinset s m (timeT m (k + 1) s - 1) =
        visitedAtLeastFinset s m (timeT m k s) := by
      refine (Finset.eq_of_subset_of_card_le (visitedAtLeastFinset_mono (by omega)) ?_).symm
      rw [← visitedAtLeastCount_def, ← visitedAtLeastCount_def]
      omega
    rw [hfin_ins, hpred_eq, visitedAtLeastFinset_timeT_eq hm hne_k]; ext z
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨j, ⟨hj1, hjk⟩, rfl⟩)
      · exact ⟨k + 1, ⟨by omega, le_rfl⟩, rfl⟩
      · exact ⟨j, ⟨hj1, Nat.le_succ_of_le hjk⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hjk1⟩, rfl⟩
      exact (eq_or_lt_of_le hjk1).elim (fun h ↦ Or.inl (h ▸ rfl))
        (fun h ↦ Or.inr ⟨j, ⟨hj1, Nat.le_of_lt_succ h⟩, rfl⟩)

/-- The hitting locations $L_m^1, \dots, L_m^k$ are pairwise distinct. -/
theorem locL_ne_of_lt {s : ℕ → ℤ} {m k : ℕ} (hm : 1 ≤ m)
    (hne : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty) {j₁ j₂ : ℕ}
    (hj₁ : 1 ≤ j₁) (hjj : j₁ < j₂) (hj₂ : j₂ ≤ k) : locL m j₁ s ≠ locL m j₂ s := by
  rcases hne with ⟨N, hN⟩
  have hne₁ : {n : ℕ | j₁ ≤ visitedAtLeastCount s m n}.Nonempty :=
    ⟨N, le_trans (by omega : j₁ ≤ k) hN⟩
  obtain ⟨_, _, hnotMem, _, _⟩ := visitedAtLeastFinset_timeT_step hm ⟨N, hN⟩ (by omega) hj₂
  have hlt := timeT_strictMono_of_nonempty hm ⟨N, hN⟩ hjj hj₂
  have hmem₁ : locL m j₁ s ∈ visitedAtLeastFinset s m (timeT m j₁ s) := by
    rw [visitedAtLeastFinset_timeT_eq hm hne₁]
    exact Finset.mem_image.mpr ⟨j₁, Finset.mem_Icc.mpr ⟨hj₁, le_rfl⟩, rfl⟩
  exact fun heq ↦ hnotMem (heq ▸ visitedAtLeastFinset_mono (by omega) hmem₁)

/-- At time $T_m^1$ ($m \ge 1$), the maximum local time is exactly $m$. -/
theorem maxLocalTime_timeT_one_eq {s : ℕ → ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hne : {n : ℕ | 1 ≤ visitedAtLeastCount s m n}.Nonempty) :
    maxLocalTime s (timeT m 1 s) = m := by
  obtain ⟨ht_pos, hprev_cnt, _, hloc, _⟩ := visitedAtLeastFinset_timeT_step hm hne le_rfl le_rfl
  have hprev_lt : maxLocalTime s (timeT m 1 s - 1) < m := by
    rw [visitedAtLeastCount_def] at hprev_cnt
    exact (visitedAtLeastFinset_eq_empty_iff_maxLocalTime_lt hm).mp
      (Finset.card_eq_zero.mp (by omega))
  have hsucc := maxLocalTime_succ_le s (timeT m 1 s - 1)
  rw [Nat.sub_add_cancel ht_pos] at hsucc
  have hge := hloc.symm.le.trans (localTime_le_maxLocalTime s (locL m 1 s) (timeT m 1 s))
  omega

/-- For $m \ge 1$, $T_m^1 < T_{m+1}^1$ whenever $T_{m+1}^1$ is finite ($s \in C_m^1$). -/
theorem eventC_one_of_nonempty {m : ℕ} (hm : 1 ≤ m) {s : ℕ → ℤ}
    (hne : {n : ℕ | 1 ≤ visitedAtLeastCount s (m + 1) n}.Nonempty) : s ∈ eventC m 1 := by
  rw [eventC_def, Set.mem_ofPred_eq]
  obtain ⟨ht_pos, _, _, hloc, _⟩ :=
    visitedAtLeastFinset_timeT_step (by omega : 1 ≤ m + 1) hne le_rfl le_rfl
  have hsucc := localTime_succ s (locL (m + 1) 1 s) (timeT (m + 1) 1 s - 1)
  rw [Nat.sub_add_cancel ht_pos, locL_def, ite_eq_left rfl] at hsucc; rw [locL_def] at hloc
  have hcnt_pos : 1 ≤ visitedAtLeastCount s m (timeT (m + 1) 1 s - 1) := by
    rw [visitedAtLeastCount_def]
    exact Finset.card_pos.mpr
      ⟨s (timeT (m + 1) 1 s), (mem_visitedAtLeastFinset_iff hm).mpr (by omega)⟩
  obtain ⟨heq1, _, _⟩ := timeT_eq_sInf_and_count_eq hm ⟨_, hcnt_pos⟩
  have hle : timeT m 1 s ≤ timeT (m + 1) 1 s - 1 := heq1 ▸ Nat.sInf_le hcnt_pos
  omega

/-- **Equation (2.6)** (`eq:2.6`, `Hu-Song-Zhou-11-4.tex:258`):
$C_m^k = \{\exists n \ge 0 : \#\mathcal{K}(n) = k \text{ and } \xi(n) = m\}$. -/
theorem mem_eventC_iff_mem_eventCExists {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {s : ℕ → ℤ}
    (hne : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty)
    (hne1 : {n : ℕ | 1 ≤ visitedAtLeastCount s (m + 1) n}.Nonempty) :
    s ∈ eventC m k ↔ s ∈ eventCExists m k := by
  refine ⟨eventC_subset_eventCExists hm hk hne, fun hEx ↦ ?_⟩
  rw [eventCExists_def, Set.mem_ofPred_eq] at hEx
  obtain ⟨n, hfav, hmax⟩ := hEx
  rw [eventC_def, Set.mem_ofPred_eq]
  have hn_pos : 1 ≤ n := by
    by_contra! hn0; rw [show n = 0 by omega, maxLocalTime_zero] at hmax; omega
  have hfin_eq : favoriteSiteFinset s n = visitedAtLeastFinset s m n := by
    ext z; rw [mem_favoriteSiteFinset_iff hn_pos, mem_favoriteSiteSet_iff,
      mem_visitedAtLeastFinset_iff hm, hmax]
    have := hmax ▸ localTime_le_maxLocalTime s z n; omega
  have hcnt_n : visitedAtLeastCount s m n = k := by
    rw [visitedAtLeastCount_def, ← hfin_eq, ← favoriteSiteCount_eq_card_finset hn_pos, hfav]
  obtain ⟨heq_k, _, _⟩ := timeT_eq_sInf_and_count_eq hm hne
  have htk_le : timeT m k s ≤ n := heq_k ▸ Nat.sInf_le (show k ≤ visitedAtLeastCount s m n by omega)
  obtain ⟨_, hcnt1, _⟩ := timeT_eq_sInf_and_count_eq (by omega : 1 ≤ m + 1) hne1
  have hn_lt : n < timeT (m + 1) 1 s := by
    by_contra! hle
    have h1 := hcnt1.symm.le.trans (visitedAtLeastCount_mono s (m + 1) hle)
    have h2 := (visitedAtLeastCount_pos_iff_le_maxLocalTime (by omega : 1 ≤ m + 1)).mp
      (by omega : 0 < visitedAtLeastCount s (m + 1) n)
    omega
  omega

/-- Equivalence between `k ≤ maxFavAtLevel m s` and `s ∈ eventC m k`. -/
theorem le_maxFavAtLevel_iff_mem_eventC {m k : ℕ} (hm : 1 ≤ m) {s : ℕ → ℤ}
    (hne : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty)
    (hne1 : {n : ℕ | 1 ≤ visitedAtLeastCount s (m + 1) n}.Nonempty) :
    k ≤ maxFavAtLevel m s ↔ s ∈ eventC m k := by
  rw [maxFavAtLevel_def, eventC_def, Set.mem_ofPred_eq]
  obtain ⟨heq_k, hcnt_k, _⟩ := timeT_eq_sInf_and_count_eq hm hne
  obtain ⟨ht1_pos, _, _, _, _⟩ :=
    visitedAtLeastFinset_timeT_step (by omega : 1 ≤ m + 1) hne1 le_rfl le_rfl
  refine ⟨fun hle ↦ by have : timeT m k s ≤ timeT (m + 1) 1 s - 1 := heq_k ▸ Nat.sInf_le hle; omega,
    fun hlt ↦ ?_⟩
  have := visitedAtLeastCount_mono s m (by omega : timeT m k s ≤ timeT (m + 1) 1 s - 1); omega

/-- Equivalence between `k < maxFavAtLevel m s` and `s ∈ eventC m (k + 1)`. -/
theorem lt_maxFavAtLevel_iff_mem_eventC_succ {m k : ℕ} (hm : 1 ≤ m) {s : ℕ → ℤ}
    (hne : {n : ℕ | k + 1 ≤ visitedAtLeastCount s m n}.Nonempty)
    (hne1 : {n : ℕ | 1 ≤ visitedAtLeastCount s (m + 1) n}.Nonempty) :
    k < maxFavAtLevel m s ↔ s ∈ eventC m (k + 1) :=
  le_maxFavAtLevel_iff_mem_eventC hm hne hne1

/-- Sharp repaired version of $\widetilde{A}_m^k$ (`Hu-Song-Zhou-11-4.tex:249`) closing the right
endpoint at $T_m^k \wedge T_{m+1}^1$. -/
def eventATildeClosed (m k : ℕ) : Set (ℕ → ℤ) :=
  {s : ℕ → ℤ |
    ∀ n : ℕ, timeT m (k - 1) s ≤ n → n ≤ min (timeT m k s) (timeT (m + 1) 1 s) →
      (n : ℝ) < (timeT m (k - 1) s : ℝ) + (m : ℝ) / 2 →
      ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → s n ≠ locL m j s}

theorem eventATildeClosed_def (m k : ℕ) :
    eventATildeClosed m k =
      {s : ℕ → ℤ |
        ∀ n : ℕ, timeT m (k - 1) s ≤ n → n ≤ min (timeT m k s) (timeT (m + 1) 1 s) →
          (n : ℝ) < (timeT m (k - 1) s : ℝ) + (m : ℝ) / 2 →
          ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → s n ≠ locL m j s} := by rfl

/-- Sharp repaired intersection $\widetilde{B}_m^{k,\mathrm{cl}} := \bigcap_{j=2}^k
\widetilde{A}_m^{j,\mathrm{cl}}$. -/
def eventBTildeClosed (m k : ℕ) : Set (ℕ → ℤ) :=
  ⋂ j ∈ Set.Icc 2 k, eventATildeClosed m j

theorem eventBTildeClosed_def (m k : ℕ) :
    eventBTildeClosed m k = ⋂ j ∈ Set.Icc 2 k, eventATildeClosed m j := by rfl

@[simp]
theorem eventATildeClosed_two (m : ℕ) : eventATildeClosed m 2 = Set.univ := by
  ext s; simp only [eventATildeClosed, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro _ _ _ _ j hj1 hj0; omega

theorem eventATildeClosed_subset_eventATilde (m k : ℕ) :
    eventATildeClosed m k ⊆ eventATilde m k := by
  intro s hs
  rw [eventATilde_def, Set.mem_ofPred_eq]
  intro n hge hlt j hj1 hj2
  have hlt1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt2 := lt_of_lt_of_le hlt (min_le_right _ _)
  exact hs n hge (le_min (Nat.cast_lt.mp (lt_of_lt_of_le hlt2 (min_le_left _ _))).le
    (Nat.cast_lt.mp (lt_of_lt_of_le hlt2 (min_le_right _ _))).le) hlt1 j hj1 hj2

theorem eventBTildeClosed_subset_eventBTilde (m k : ℕ) :
    eventBTildeClosed m k ⊆ eventBTilde m k := by
  rw [eventBTildeClosed_def, eventBTilde_def]
  exact Set.iInter₂_mono fun j _ ↦ eventATildeClosed_subset_eventATilde m j

theorem eventBTildeClosed_succ (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    eventBTildeClosed m (k + 1) = eventBTildeClosed m k ∩ eventATildeClosed m (k + 1) := by
  ext s; simp only [eventBTildeClosed, Set.mem_iInter, Set.mem_Icc, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun j ⟨h1, h2⟩ ↦ h j ⟨h1, le_trans h2 (Nat.le_succ k)⟩,
      h (k + 1) ⟨by omega, le_rfl⟩⟩,
    fun ⟨h1, h2⟩ j ⟨hj2, hjk1⟩ ↦ (eq_or_lt_of_le hjk1).elim (fun h ↦ h ▸ h2)
      (fun h ↦ h1 j ⟨hj2, Nat.le_of_lt_succ h⟩)⟩

/-- **Sharp Equation (4.8)** (`eq:4.8`, `Hu-Song-Zhou-11-4.tex:551`):
$C_m^{k+1} = C_m^k \cap A_m^{k+1} \cap \widetilde{A}_m^{k+1,\mathrm{cl}}$. -/
theorem mem_eventC_succ_iff {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {s : ℕ → ℤ}
    (hne : {n : ℕ | k + 1 ≤ visitedAtLeastCount s m n}.Nonempty)
    (hne1 : {n : ℕ | 1 ≤ visitedAtLeastCount s (m + 1) n}.Nonempty) :
    s ∈ eventC m (k + 1) ↔
      s ∈ eventC m k ∧ s ∈ eventA m (k + 1) ∧ s ∈ eventATildeClosed m (k + 1) := by
  have hne_k : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty :=
    let ⟨N, hN⟩ := hne; ⟨N, le_trans (Nat.le_succ k) hN⟩
  have htk_lt : timeT m k s < timeT m (k + 1) s :=
    timeT_strictMono_of_nonempty hm hne (Nat.lt_succ_self k) le_rfl
  constructor
  · intro hs; rw [eventC_def, Set.mem_ofPred_eq] at hs
    have hno_hit : ∀ n : ℕ, timeT m k s < n → n ≤ timeT m (k + 1) s →
        ∀ j : ℕ, 1 ≤ j → j ≤ k → s n ≠ locL m j s := fun n hnk hn_le j hj1 hjk heq ↦ by
      have hloc_j := localTime_locL_eq_of_nonempty hm hne hj1 (by omega)
      have htj_le : timeT m j s ≤ timeT m k s := (eq_or_lt_of_le hjk).elim (fun h ↦ h ▸ le_rfl)
        (fun h ↦ (timeT_strictMono_of_nonempty hm hne h (by omega)).le)
      have hloc_pred := hloc_j.symm.le.trans
        (localTime_mono s (locL m j s) (show timeT m j s ≤ n - 1 by omega))
      have hloc_n : m + 1 ≤ localTime s (locL m j s) n := by
        have hsucc := localTime_succ s (locL m j s) (n - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n), ite_eq_left heq] at hsucc; omega
      obtain ⟨heq1, _, _⟩ := timeT_eq_sInf_and_count_eq (by omega : 1 ≤ m + 1) hne1
      have hle1 : timeT (m + 1) 1 s ≤ n := by
        refine heq1 ▸ Nat.sInf_le ?_
        rw [Set.mem_ofPred_eq, visitedAtLeastCount_def]
        exact Finset.card_pos.mpr ⟨locL m j s, (mem_visitedAtLeastFinset_iff (by omega)).mpr hloc_n⟩
      omega
    have hmin_eq : min (timeT m (k + 1) s) (timeT (m + 1) 1 s) = timeT m (k + 1) s :=
      min_eq_left hs.le
    refine ⟨by rw [eventC_def, Set.mem_ofPred_eq]; omega, ?_, ?_⟩
    · rw [eventA_def, ite_eq_right (by omega), Set.mem_ofPred_eq, Nat.add_sub_cancel, hmin_eq]
      refine ⟨fun n hn_ge hn_le j hj1 hjk1 ↦ ?_, fun n hnk hn_le ↦ hno_hit n hnk hn_le k hk le_rfl⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
      exact hno_hit n (Nat.cast_lt.mp (by linarith : (timeT m k s : ℝ) < (n : ℝ)))
        hn_le j hj1 (by omega)
    · rw [eventATildeClosed, Set.mem_ofPred_eq, Nat.add_sub_cancel, hmin_eq]
      intro n hn_ge hn_le _ j hj1 hjk1
      exact (eq_or_lt_of_le hn_ge).elim
        (fun h ↦ by
          rw [← h, ← locL_def m k s]
          exact (locL_ne_of_lt hm hne hj1 (by omega) (by omega)).symm)
        (fun h ↦ hno_hit n h hn_le j hj1 (by omega))
  · rintro ⟨hCk, hA, hAT⟩; rw [eventC_def, Set.mem_ofPred_eq] at hCk ⊢
    by_contra! hle
    have hmin_eq : min (timeT m (k + 1) s) (timeT (m + 1) 1 s) = timeT (m + 1) 1 s :=
      min_eq_right hle
    obtain ⟨ht1_pos, _, _, hloc1, _⟩ :=
      visitedAtLeastFinset_timeT_step (by omega : 1 ≤ m + 1) hne1 le_rfl le_rfl
    have hsucc := localTime_succ s (locL (m + 1) 1 s) (timeT (m + 1) 1 s - 1)
    rw [Nat.sub_add_cancel ht1_pos, locL_def, ite_eq_left rfl] at hsucc; rw [locL_def] at hloc1
    have hmem_pred : s (timeT (m + 1) 1 s) ∈ visitedAtLeastFinset s m (timeT (m + 1) 1 s - 1) :=
      (mem_visitedAtLeastFinset_iff hm).mpr (by omega)
    obtain ⟨_, hcnt_k, _⟩ := timeT_eq_sInf_and_count_eq hm hne_k
    obtain ⟨_, _, hlt_k1⟩ := timeT_eq_sInf_and_count_eq hm hne
    have hcnt_pred : visitedAtLeastCount s m (timeT (m + 1) 1 s - 1) = k := by
      have h1 := visitedAtLeastCount_mono s m (by omega : timeT m k s ≤ timeT (m + 1) 1 s - 1)
      have h2 := hlt_k1 (timeT (m + 1) 1 s - 1) (by omega); omega
    have hfin_pred : visitedAtLeastFinset s m (timeT (m + 1) 1 s - 1) =
        visitedAtLeastFinset s m (timeT m k s) := by
      refine (Finset.eq_of_subset_of_card_le (visitedAtLeastFinset_mono (by omega)) ?_).symm
      rw [← visitedAtLeastCount_def, ← visitedAtLeastCount_def]
      omega
    rw [hfin_pred, visitedAtLeastFinset_timeT_eq hm hne_k] at hmem_pred
    obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hmem_pred
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    rw [eventA_def, ite_eq_right (by omega), Set.mem_ofPred_eq, Nat.add_sub_cancel, hmin_eq] at hA
    rw [eventATildeClosed, Set.mem_ofPred_eq, Nat.add_sub_cancel, hmin_eq] at hAT
    rcases eq_or_lt_of_le hjk with rfl | hj_lt
    · exact hA.2 (timeT (m + 1) 1 s) hCk le_rfl hj_eq.symm
    · by_cases hge : (timeT m k s : ℝ) + (m : ℝ) / 2 ≤ (timeT (m + 1) 1 s : ℝ)
      · exact hA.1 (timeT (m + 1) 1 s) hge le_rfl j hj1 (by omega) hj_eq.symm
      · exact hAT (timeT (m + 1) 1 s) hCk.le le_rfl (lt_of_not_ge hge) j hj1 (by omega) hj_eq.symm

/-- **Sharp Equations (2.7) and (4.7)** (`eq:2.7`, `eq:4.7`, `Hu-Song-Zhou-11-4.tex:267, 547`):
for $m \ge 1$ and $k \ge 1$, $C_m^k = B_m^k \cap \widetilde{B}_m^{k,\mathrm{cl}}$. -/
theorem mem_eventC_iff_mem_eventB_and_eventBTildeClosed {m : ℕ} (hm : 1 ≤ m) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {s : ℕ → ℤ},
      {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty →
      {n : ℕ | 1 ≤ visitedAtLeastCount s (m + 1) n}.Nonempty →
      (s ∈ eventC m k ↔ s ∈ eventB m k ∧ s ∈ eventBTildeClosed m k)
  | 0, hk, _, _, _ => by omega
  | 1, _, s, _, hne1 => by
    have hC1 := eventC_one_of_nonempty hm hne1
    have hB1 : s ∈ eventB m 1 := by simp [eventB_def, eventA_def]
    have hBT1 : s ∈ eventBTildeClosed m 1 := by
      simp only [eventBTildeClosed, Set.mem_iInter, Set.mem_Icc]; intro j ⟨h1, h2⟩; omega
    simp [hC1, hB1, hBT1]
  | k + 2, _, s, hne, hne1 => by
    have hne_k1 : {n : ℕ | k + 1 ≤ visitedAtLeastCount s m n}.Nonempty :=
      let ⟨N, hN⟩ := hne; ⟨N, le_trans (Nat.le_succ _) hN⟩
    have ih := mem_eventC_iff_mem_eventB_and_eventBTildeClosed hm (by omega : 1 ≤ k + 1) hne_k1 hne1
    rw [mem_eventC_succ_iff hm (by omega : 1 ≤ k + 1) hne hne1, ih,
      eventB_succ m (by omega : 1 ≤ k + 1), eventBTildeClosed_succ m (by omega : 1 ≤ k + 1)]
    simp only [Set.mem_inter_iff]; tauto

/-- Valid forward inclusion of Equation (4.8) for the literal open-endpoint `eventATilde`. -/
theorem eventC_succ_subset_inter {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {s : ℕ → ℤ}
    (hne : {n : ℕ | k + 1 ≤ visitedAtLeastCount s m n}.Nonempty)
    (hne1 : {n : ℕ | 1 ≤ visitedAtLeastCount s (m + 1) n}.Nonempty) (hs : s ∈ eventC m (k + 1)) :
    s ∈ eventC m k ∧ s ∈ eventA m (k + 1) ∧ s ∈ eventATilde m (k + 1) := by
  obtain ⟨hCk, hA, hAT⟩ := (mem_eventC_succ_iff hm hk hne hne1).mp hs
  exact ⟨hCk, hA, eventATildeClosed_subset_eventATilde m (k + 1) hAT⟩

/-- Valid forward inclusion of Equation (2.7) for the literal open-endpoint `eventBTilde`. -/
theorem eventC_subset_eventB_inter_eventBTilde {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {s : ℕ → ℤ}
    (hne : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty)
    (hne1 : {n : ℕ | 1 ≤ visitedAtLeastCount s (m + 1) n}.Nonempty) (hs : s ∈ eventC m k) :
    s ∈ eventB m k ∧ s ∈ eventBTilde m k := by
  obtain ⟨hB, hBT⟩ := (mem_eventC_iff_mem_eventB_and_eventBTildeClosed hm hk hne hne1).mp hs
  exact ⟨hB, eventBTildeClosed_subset_eventBTilde m k hBT⟩

/-! #### Counterexample to the literal open-endpoint reverse inclusion in (2.7) and (4.8) -/

private def openEndpointCounterCyl : Set (ℕ → ℤ) :=
  {s : ℕ → ℤ | ∀ i ≤ 9, s i = if i % 2 = 0 then 0 else 1}

private theorem counterCyl_mem_B_BTilde_not_C {s : ℕ → ℤ} (hs : s ∈ openEndpointCounterCyl)
    (hne3 : {n : ℕ | 3 ≤ visitedAtLeastCount s 4 n}.Nonempty) :
    s ∈ eventC 4 2 ∧ s ∈ eventA 4 3 ∧ s ∈ eventATilde 4 3 ∧
      s ∈ eventB 4 3 ∧ s ∈ eventBTilde 4 3 ∧ s ∉ eventC 4 3 := by
  have hvis_eq (m n : ℕ) (hm : 1 ≤ m) (hn : n ≤ 9) :
      visitedAtLeastFinset s m n = ({0, 1} : Finset ℤ).filter fun z ↦
        m ≤ ((Finset.Ioc 0 n).filter fun k ↦ (if k % 2 = 0 then (0 : ℤ) else 1) = z).card := by
    have hloc (z : ℤ) : localTime s z n =
        ((Finset.Ioc 0 n).filter fun k ↦ (if k % 2 = 0 then (0 : ℤ) else 1) = z).card := by
      rw [localTime_def]; congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_Ioc, and_congr_right_iff]
      intro hk; rw [hs k (by omega)]
    ext z; rw [mem_visitedAtLeastFinset_iff hm, hloc, Finset.mem_filter]
    simp only [Finset.mem_insert, Finset.mem_singleton, iff_and_self]
    intro hge; obtain ⟨k, hk⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < m) hge)
    have hk' := (Finset.mem_filter.mp hk).2
    split_ifs at hk' <;> [exact Or.inl hk'.symm; exact Or.inr hk'.symm]
  have hcnt_4 : ∀ n ≤ 9, visitedAtLeastCount s 4 n = if n < 7 then 0 else if n = 7 then 1 else 2 :=
    fun n hn ↦ by
      rw [visitedAtLeastCount_def, hvis_eq 4 n (by omega) hn]; interval_cases n <;> decide
  have hcnt_5 : ∀ n ≤ 9, visitedAtLeastCount s 5 n = if n < 9 then 0 else 1 :=
    fun n hn ↦ by
      rw [visitedAtLeastCount_def, hvis_eq 5 n (by omega) hn]; interval_cases n <;> decide
  have hT_eq (m k t : ℕ) (hm : 1 ≤ m) (ht : k ≤ visitedAtLeastCount s m t)
      (hmin : ∀ n < t, visitedAtLeastCount s m n < k) : timeT m k s = t := by
    rw [(timeT_eq_sInf_and_count_eq hm ⟨t, ht⟩).1]
    exact le_antisymm (Nat.sInf_le ht) (le_csInf ⟨t, ht⟩ fun n hn ↦ by
      by_contra! hlt; have := hmin n hlt; simp only [Set.mem_ofPred_eq] at hn; omega)
  have hT41 : timeT 4 1 s = 7 := hT_eq 4 1 7 (by omega) (by rw [hcnt_4 7 (by omega)]; decide)
    fun n hn ↦ by rw [hcnt_4 n (by omega), ite_eq_left hn]; omega
  have hT42 : timeT 4 2 s = 8 := hT_eq 4 2 8 (by omega) (by rw [hcnt_4 8 (by omega)]; decide)
    fun n hn ↦ by have hc := hcnt_4 n (by omega); split_ifs at hc <;> omega
  have hT51 : timeT 5 1 s = 9 := hT_eq 5 1 9 (by omega) (by rw [hcnt_5 9 (by omega)]; decide)
    fun n hn ↦ by rw [hcnt_5 n (by omega), ite_eq_left hn]; omega
  have hT43_ge : 10 ≤ timeT 4 3 s := by
    obtain ⟨_, hcnt3, _⟩ := timeT_eq_sInf_and_count_eq (by omega : 1 ≤ 4) hne3
    by_contra! hlt; have hc := hcnt_4 (timeT 4 3 s) (by omega); split_ifs at hc <;> omega
  have hL41 : locL 4 1 s = 1 := by rw [locL_def, hT41, hs 7 (by omega)]; decide
  have hL42 : locL 4 2 s = 0 := by rw [locL_def, hT42, hs 8 (by omega)]; decide
  have hA43 : s ∈ eventA 4 3 := by
    rw [eventA_def, ite_eq_right (by omega), Set.mem_ofPred_eq,
      show min (timeT 4 3 s) (timeT 5 1 s) = 9 by rw [hT51]; exact min_eq_right (by omega),
      show 3 - 1 = 2 by rfl, hT42, hL42]
    refine ⟨fun n hn1 hn2 _ _ _ ↦ by
        have : (n : ℝ) ≤ 9 := by exact_mod_cast hn2
        norm_num at hn1; linarith,
      fun n hn1 hn2 ↦ by rw [show n = 9 by omega, hs 9 (by omega)]; decide⟩
  have hAT43 : s ∈ eventATilde 4 3 := by
    rw [eventATilde_def, Set.mem_ofPred_eq, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl,
      hT42, hT51]
    intro n hn1 hn2 j hj1 hj2
    have hn_lt : n < 9 :=
      Nat.cast_lt.mp (lt_of_lt_of_le hn2 ((min_le_right _ _).trans (min_le_right _ _)))
    rw [show n = 8 by omega, show j = 1 by omega, hL41, hs 8 (by omega)]; decide
  have hA42 : s ∈ eventA 4 2 := by
    rw [eventA_def, ite_eq_right (by omega), Set.mem_ofPred_eq, show 2 - 1 = 1 by rfl,
      hT41, hT42, hT51, hL41]
    exact ⟨fun _ _ _ j hj1 hj0 ↦ by omega,
      fun n hn1 hn2 ↦ by rw [show n = 8 by omega, hs 8 (by omega)]; decide⟩
  refine ⟨by rw [eventC_def, Set.mem_ofPred_eq, hT42, hT51]; omega, hA43, hAT43, ?_, ?_,
    by rw [eventC_def, Set.mem_ofPred_eq, hT51]; omega⟩
  · simp only [eventB_def, Set.mem_iInter, Set.mem_Icc]; intro j ⟨h1, h3⟩; interval_cases j
    · simp [eventA_def]
    · exact hA42
    · exact hA43
  · simp only [eventBTilde_def, Set.mem_iInter, Set.mem_Icc]; intro j ⟨h2, h3⟩; interval_cases j
    · simp [eventATilde_two]
    · exact hAT43

private theorem walkLaw0_openEndpointCounterCyl_pos {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < (walkLaw0 p).real openEndpointCounterCyl := by
  let S : ℕ → Set (ℕ → ℤ) := fun n ↦ {s : ℕ → ℤ | ∀ i ≤ n, s i = if i % 2 = 0 then 0 else 1}
  have hS_piLE : ∀ n : ℕ, MeasurableSet[Filtration.piLE n] (S n) := fun n ↦
    measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ by
      simp only [S, Set.mem_ofPred_eq]
      exact forall_congr' fun i ↦ imp_congr_right fun hi ↦ by rw [h i hi]
  have hstep : ∀ n : ℕ, 0 < walkLaw0 p (S n) → 0 < walkLaw0 p (S (n + 1)) := fun n hpos ↦ by
    let target : ℤ := if (n + 1) % 2 = 0 then 0 else 1
    have hsplit : S (n + 1) = S n ∩ (fun s : ℕ → ℤ ↦ s (n + 1)) ⁻¹' {target} := by
      ext s; simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, target]
      exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.le_succ_of_le hi), h (n + 1) le_rfl⟩,
        fun ⟨h1, h2⟩ i hi ↦ (eq_or_lt_of_le hi).elim (fun e ↦ e ▸ h2)
          (fun l ↦ h1 i (Nat.le_of_lt_succ l))⟩
    rw [hsplit, walkLaw0_def, Measure.markovChainLaw_inter_preimage_eval_succ
      (ν := Measure.dirac 0) (κ := integerWalk p) n (hS_piLE n) MeasurableSet.of_discrete,
      ← walkLaw0_def]
    have hval : ∀ s ∈ S n, integerWalk p (s n) {target} =
        if n % 2 = 0 then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)) := by
      intro s hs; have hsn := hs n le_rfl; dsimp only [target]
      by_cases he : n % 2 = 0
      · rw [ite_eq_left he] at hsn ⊢
        rw [ite_eq_right (by omega : (n + 1) % 2 ≠ 0), hsn, show (1 : ℤ) = 0 + 1 by rfl,
          integerWalk_apply_add_one]
      · rw [ite_eq_right he] at hsn ⊢
        rw [ite_eq_left (by omega : (n + 1) % 2 = 0), hsn, show (0 : ℤ) = 1 - 1 by rfl,
          integerWalk_apply_sub_one]
    rw [setLIntegral_congr_fun (Filtration.piLE.le n _ (hS_piLE n)) hval, lintegral_const,
      Measure.restrict_apply_univ]
    have hc_pos : 0 < if n % 2 = 0 then
        ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)) := by
      split_ifs
      · exact ENNReal.ofReal_pos.mpr hp0
      · exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)
    exact ENNReal.mul_pos hc_pos.ne' hpos.ne'
  have hS0 : 0 < walkLaw0 p (S 0) := by
    have h1 : walkLaw0 p (S 0) = 1 := by
      rw [← measure_univ (μ := walkLaw0 p)]; refine measure_congr ?_
      rw [walkLaw0_def]
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (integerWalk p) 0] with s hs0
      exact ⟨fun _ ↦ trivial, fun _ i hi ↦ by
        obtain rfl := Nat.le_zero.mp hi; simpa using hs0⟩
    rw [h1]; exact zero_lt_one
  have hS9 : 0 < walkLaw0 p openEndpointCounterCyl :=
    hstep 8 (hstep 7 (hstep 6 (hstep 5 (hstep 4 (hstep 3 (hstep 2 (hstep 1 (hstep 0 hS0))))))))
  rw [measureReal_def]; exact ENNReal.toReal_pos hS9.ne' (measure_ne_top _ _)

/-- **Positive-probability disproof** of the literal open-endpoint reverse inclusion in Equations
(2.7) and (4.8) (`Hu-Song-Zhou-11-4.tex:249, 267, 547, 551`): for every $p \in (1/2, 1)$,
$\mathbf{P}((B_4^3 \cap \widetilde{B}_4^3) \setminus C_4^3) > 0$. -/
theorem prob_eventB_inter_eventBTilde_sdiff_eventC_pos {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < (walkLaw0 p).real ((eventB 4 3 ∩ eventBTilde 4 3) \ eventC 4 3) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hae : openEndpointCounterCyl ≤ᵐ[walkLaw0 p]
      ((eventB 4 3 ∩ eventBTilde 4 3) \ eventC 4 3) := by
    filter_upwards [ae_nonempty_visitedAtLeastCount_ge hp0 hp1 (ne_of_gt hp) 0] with s hs hcyl
    obtain ⟨_, _, _, hB, hBT, hnotC⟩ := counterCyl_mem_B_BTilde_not_C hcyl (hs 4 (by omega) 3)
    exact ⟨⟨hB, hBT⟩, hnotC⟩
  refine lt_of_lt_of_le (walkLaw0_openEndpointCounterCyl_pos hp0 hp1) ?_
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)

/-- **Pathwise disproof** of the literal open-endpoint reverse inclusion in Equations (2.7) and
(4.8) (`Hu-Song-Zhou-11-4.tex:249, 267, 547, 551`). -/
theorem exists_not_mem_eventC_of_mem_eventB_inter_eventBTilde :
    ∃ s : ℕ → ℤ, s 0 = 0 ∧ (∀ n : ℕ, |s (n + 1) - s n| = 1) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty) ∧
      s ∈ eventC 4 2 ∧ s ∈ eventA 4 3 ∧ s ∈ eventATilde 4 3 ∧
      s ∈ eventB 4 3 ∧ s ∈ eventBTilde 4 3 ∧ s ∉ eventC 4 3 := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  have hp0 : 0 < (p : ℝ) := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  let Good : Set (ℕ → ℤ) :=
    {s : ℕ → ℤ | s 0 = 0 ∧ (∀ n : ℕ, s (n + 1) = s n + 1 ∨ s (n + 1) = s n - 1) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty}
  have hpos : 0 < walkLaw0 p (openEndpointCounterCyl ∩ Good) := by
    have heq : walkLaw0 p (openEndpointCounterCyl ∩ Good) = walkLaw0 p openEndpointCounterCyl := by
      refine measure_congr ?_
      filter_upwards [ae_init_and_unit_steps_walkLaw p 0,
        ae_nonempty_visitedAtLeastCount_ge hp0 hp1 (by norm_num [p] : (p : ℝ) ≠ 1 / 2) 0] with
        s ⟨h0, hstep⟩ hne
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h0, hstep, hne⟩⟩
    rw [heq]; exact (ENNReal.toReal_pos_iff.mp (walkLaw0_openEndpointCounterCyl_pos hp0 hp1)).1
  have hne_set : (openEndpointCounterCyl ∩ Good).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
    by rw [h, measure_empty] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨s, hcyl, h0, hstep, hne⟩ := hne_set
  obtain ⟨hC42, hA43, hAT43, hB43, hBT43, hnotC43⟩ :=
    counterCyl_mem_B_BTilde_not_C hcyl (hne 4 (by omega) 3)
  exact ⟨s, h0, fun n ↦ by rcases hstep n with h | h <;> rw [h] <;> norm_num,
    hne, hC42, hA43, hAT43, hB43, hBT43, hnotC43⟩

/-! ### 2. Lemma 3.4 (`lem:4.2`, `Hu-Song-Zhou-11-4.tex:540-593`) -/

/-- Equation (4.10) (`Hu-Song-Zhou-11-4.tex:568`). -/
theorem exists_large_m_log_bound {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ M' : ℕ, 1 ≤ M' ∧ ∀ m : ℕ, M' ≤ m →
      (1 - ε) * lambdaParam p *
        Real.log (Real.exp ((m + 1 : ℝ) / ((1 - ε / 2) * lambdaParam p)) + (m : ℝ) / 2) ≤
        (m : ℝ) := by
  have hlam : 0 < lambdaParam p := lambdaParam_pos hp hp1
  have hden_pos : 0 < (1 - ε / 2) * lambdaParam p := mul_pos (by linarith) hlam
  have hgap_pos : 0 < 1 - (1 - ε) / (1 - ε / 2) :=
    sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have h_exp_dom : ∀ᶠ m : ℕ in atTop,
      (m : ℝ) / 2 ≤ Real.exp ((m + 1 : ℝ) / ((1 - ε / 2) * lambdaParam p)) := by
    have ht1 : Tendsto
        (fun m : ℕ ↦ (m : ℝ) / Real.exp (((1 - ε / 2) * lambdaParam p)⁻¹ * (m : ℝ)))
        atTop (𝓝 0) := by
      have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (inv_pos.mpr hden_pos))).const_mul
        ((1 - ε / 2) * lambdaParam p)
      simp only [mul_zero] at h0
      refine h0.congr fun m ↦ ?_
      simp only [Function.comp_apply, pow_one, Real.exp_neg, div_eq_mul_inv]
      field_simp [hden_pos.ne', (show 2 - ε ≠ 0 by linarith)]
    filter_upwards [ht1.eventually (gt_mem_nhds zero_lt_one)] with m hm
    have hm_le := ((div_lt_one (Real.exp_pos _)).mp hm).le
    have hmono : Real.exp (((1 - ε / 2) * lambdaParam p)⁻¹ * (m : ℝ)) ≤
        Real.exp ((m + 1 : ℝ) / ((1 - ε / 2) * lambdaParam p)) := by
      apply Real.exp_le_exp.mpr; rw [div_eq_inv_mul (m + 1 : ℝ)]
      exact mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ (m : ℝ) + 1 by linarith)
        (inv_pos.mpr hden_pos).le
    linarith
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp h_exp_dom
  let B : ℝ := (1 - ε) / (1 - ε / 2) + (1 - ε) * lambdaParam p * Real.log 2
  refine ⟨max (max M₁ 1) (⌈B / (1 - (1 - ε) / (1 - ε / 2))⌉₊ + 1),
    le_trans (le_max_right M₁ 1) (le_max_left _ _), fun m hm ↦ ?_⟩
  have hm_M1 : M₁ ≤ m := le_trans (le_max_left M₁ 1) (le_trans (le_max_left _ _) hm)
  have hm_B : B / (1 - (1 - ε) / (1 - ε / 2)) ≤ (m : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hm))
  set x : ℝ := (m + 1 : ℝ) / ((1 - ε / 2) * lambdaParam p)
  have hlog_le : Real.log (Real.exp x + (m : ℝ) / 2) ≤ x + Real.log 2 := by
    calc Real.log (Real.exp x + (m : ℝ) / 2) ≤ Real.log (2 * Real.exp x) :=
          Real.log_le_log (by positivity) (by linarith [hM₁ m hm_M1])
      _ = x + Real.log 2 := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos x).ne', Real.log_exp]; ring
  have h1 := mul_le_mul_of_nonneg_left hlog_le
    (mul_nonneg (by linarith) hlam.le : 0 ≤ (1 - ε) * lambdaParam p)
  have h2 : (1 - ε) * lambdaParam p * (x + Real.log 2) = ((1 - ε) / (1 - ε / 2)) * (m : ℝ) + B := by
    dsimp only [x, B]; field_simp [hlam.ne', (show 1 - ε / 2 ≠ 0 by linarith)]; ring
  linarith [(div_le_iff₀ hgap_pos).mp hm_B]

/-- Shared contradiction engine for Lemma 3.4 and Equation (4.14): if $s \in E_{n'}^\epsilon$ at
$n' = t_1 + \lfloor m / 2 \rfloor$, $\exp(m / (4\lambda)) \le t_1 < t_2 < t_1 + m / 2$,
$t_1 \le \exp((m + 1) / ((1 - \epsilon / 2)\lambda))$, Equation (4.10) holds at $m$,
and $s(t_1) \ne s(t_2)$ both have local time $\ge m$ at time $n'$, then `False`. -/
theorem false_of_close_thick_hits_on_E {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε1 : ε < 1 / 2) {m t₁ t₂ : ℕ} {s : ℕ → ℤ}
    (hM' : (1 - ε) * lambdaParam p *
      Real.log (Real.exp ((m + 1 : ℝ) / ((1 - ε / 2) * lambdaParam p)) + (m : ℝ) / 2) ≤ (m : ℝ))
    (ht₁_pos : 1 ≤ t₁) (ht12 : t₁ < t₂) (hgap_lt : (t₂ : ℝ) < (t₁ : ℝ) + (m : ℝ) / 2)
    (hne : s t₁ ≠ s t₂)
    (hexp_le : Real.exp ((m : ℝ) / (4 * lambdaParam p)) ≤ (t₁ : ℝ))
    (ht₁_le_exp : (t₁ : ℝ) ≤ Real.exp ((m + 1 : ℝ) / ((1 - ε / 2) * lambdaParam p)))
    (hE : s ∈ eventE p ε (t₁ + m / 2))
    (hloc₁ : m ≤ localTime s (s t₁) (t₁ + m / 2))
    (hloc₂ : m ≤ localTime s (s t₂) (t₁ + m / 2)) : False := by
  classical
  have hlam : 0 < lambdaParam p := lambdaParam_pos hp hp1
  let n' : ℕ := t₁ + m / 2
  have ht₂_le_n' : t₂ ≤ n' := by
    have hdiff : ((t₂ - t₁ : ℕ) : ℝ) < (m : ℝ) / 2 := by rw [Nat.cast_sub ht12.le]; linarith
    have h2 : 2 * (t₂ - t₁) < m := by
      exact_mod_cast (by linarith : (2 : ℝ) * ((t₂ - t₁ : ℕ) : ℝ) < (m : ℝ))
    omega
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_n'_ge : (m : ℝ) / (4 * lambdaParam p) ≤ Real.log (n' : ℝ) := by
    rw [← Real.log_exp ((m : ℝ) / (4 * lambdaParam p))]
    exact Real.log_le_log (Real.exp_pos _) (hexp_le.trans (by exact_mod_cast Nat.le_add_right t₁ _))
  have hgap : (t₂ : ℝ) - (t₁ : ℝ) ≤ 2 * lambdaParam p * Real.log (n' : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_n'_ge (by positivity : 0 ≤ 2 * lambdaParam p)
    have heq : 2 * lambdaParam p * ((m : ℝ) / (4 * lambdaParam p)) = (m : ℝ) / 2 := by
      field_simp [hlam.ne']; ring
    linarith
  have hn'_le_rhs : (n' : ℝ) ≤
      Real.exp ((m + 1 : ℝ) / ((1 - ε / 2) * lambdaParam p)) + (m : ℝ) / 2 := by
    have h2 : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 2
    have h3 : (n' : ℝ) = (t₁ : ℝ) + ((m / 2 : ℕ) : ℝ) := by dsimp [n']; push_cast; ring
    linarith
  have hlog_n'_le : (1 - ε) * lambdaParam p * Real.log (n' : ℝ) ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log hn'_pos hn'_le_rhs)
      (mul_nonneg (by linarith) hlam.le)).trans hM'
  have hex_j : ∃ t : ℕ, t₁ < t ∧ t ≤ t₂ ∧ s t = s t₂ := ⟨t₂, ht12, le_rfl, rfl⟩
  let j : ℕ := Nat.find hex_j
  have hj_spec : t₁ < j ∧ j ≤ t₂ ∧ s j = s t₂ := Nat.find_spec hex_j
  have hj_min : ∀ t : ℕ, t₁ < t → t < j → s t ≠ s t₂ := fun t h1 h2 hst ↦
    Nat.find_min hex_j h2 ⟨h1, le_trans h2.le hj_spec.2.1, hst⟩
  let S_i : Finset ℕ := (Finset.Ico t₁ j).filter fun t ↦ s t = s t₁
  have hSi_ne : S_i.Nonempty :=
    ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hj_spec.1⟩, rfl⟩⟩
  let i : ℕ := S_i.max' hSi_ne
  have hi_mem := Finset.max'_mem S_i hSi_ne
  have hi_bounds : t₁ ≤ i ∧ i < j := Finset.mem_Ico.mp (Finset.mem_filter.mp hi_mem).1
  have hi_eq : s i = s t₁ := (Finset.mem_filter.mp hi_mem).2
  have hnot_open : notInOpenSlice s i j := (notInOpenSlice_def _ _ _).mpr fun t hit htj ↦
    ⟨hi_eq ▸ fun hst ↦ not_le_of_gt hit (Finset.le_max' S_i t
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_trans hi_bounds.1 hit.le, htj⟩, hst⟩)),
     hj_spec.2.2 ▸ hj_min t (lt_of_le_of_lt hi_bounds.1 hit) htj⟩
  have hj_filter : j ∈ (Finset.Icc (i + 1) n').filter
      (fun u : ℕ ↦ (u : ℝ) ≤ (i : ℝ) + 2 * lambdaParam p * Real.log n') := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have h1 : (j : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast hj_spec.2.1
    have h2 : (t₁ : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_bounds.1
    linarith
  have hcond : (1 - ε) * lambdaParam p * Real.log (n' : ℝ) ≤
      (min (localTime s (s i) n') (localTime s (s j) n') : ℝ) ∧
      notInOpenSlice s i j ∧ s i ≠ s j := by
    refine ⟨?_, hnot_open, by rw [hi_eq, hj_spec.2.2]; exact hne⟩
    rw [hi_eq, hj_spec.2.2]
    exact le_min (hlog_n'_le.trans (by exact_mod_cast hloc₁))
      (hlog_n'_le.trans (by exact_mod_cast hloc₂))
  let g : ℕ → ℕ → ℕ := fun a u ↦
    if (1 - ε) * lambdaParam p * Real.log (n' : ℝ) ≤
        (min (localTime s (s a) n') (localTime s (s u) n') : ℝ) ∧
        notInOpenSlice s a u ∧ s a ≠ s u then 1 else 0
  have hinner : 1 ≤ ∑ u ∈ (Finset.Icc (i + 1) n').filter
      (fun u : ℕ ↦ (u : ℝ) ≤ (i : ℝ) + 2 * lambdaParam p * Real.log n'), g i u := by
    have hle := Finset.single_le_sum (f := g i) (fun _ _ ↦ Nat.zero_le _) hj_filter
    have h1 : g i j = 1 := by simp only [g, ite_eq_left hcond]
    omega
  have hF_pos : 1 ≤ thickPairCount p ε n' s := by
    rw [thickPairCount_def, thickPairCountTwo_def]
    exact hinner.trans (Finset.single_le_sum (f := fun a : ℕ ↦
      ∑ u ∈ (Finset.Icc (a + 1) n').filter
        (fun u : ℕ ↦ (u : ℝ) ≤ (a : ℝ) + 2 * lambdaParam p * Real.log n'), g a u)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  rw [mem_eventE_iff] at hE; exact absurd hE (Nat.one_le_iff_ne_zero.mp hF_pos)

theorem timeT_next_le_exp_of_eventD {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε1 : ε < 1 / 2) {m : ℕ} {s : ℕ → ℤ}
    (hne1 : {n : ℕ | 1 ≤ visitedAtLeastCount s (m + 1) n}.Nonempty)
    (hD : s ∈ eventD p ε (timeT (m + 1) 1 s)) :
    (timeT (m + 1) 1 s : ℝ) ≤ Real.exp ((m + 1 : ℝ) / ((1 - ε / 2) * lambdaParam p)) := by
  have hlam := lambdaParam_pos hp hp1
  rw [eventD_def, Set.mem_ofPred_eq] at hD
  have hlo := hD.1; rw [maxLocalTime_timeT_one_eq (by omega : 1 ≤ m + 1) hne1] at hlo
  have hpos : (0 : ℝ) < (timeT (m + 1) 1 s : ℝ) :=
    Nat.cast_pos.mpr (visitedAtLeastFinset_timeT_step (by omega : 1 ≤ m + 1) hne1 le_rfl le_rfl).1
  have hlog : Real.log (timeT (m + 1) 1 s : ℝ) ≤ (m + 1 : ℝ) / ((1 - ε / 2) * lambdaParam p) := by
    rw [le_div_iff₀ (mul_pos (by linarith) hlam)]
    have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    linarith
  exact (Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr hlog)

/-- Existence of admissible parameters $(\epsilon, \rho)$ for Lemma 3.3 and Lemma 3.4 whenever
$1 / 2 < p < 1$. -/
theorem exists_thickPoint_params {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ ε ρ : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      1 + deltaParam p / 2 < (1 + deltaParam p) * (1 - ε) ^ 2 ∧
      0 < ρ ∧ 1 + deltaParam p < ρ * deltaParam p / 2 := by
  have hδ : 0 < deltaParam p := deltaParam_pos hp hp1
  refine ⟨min (1 / 4) (deltaParam p / (8 * (1 + deltaParam p))),
    2 * (2 + deltaParam p) / deltaParam p, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_min (by norm_num) (by positivity)
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  · have hε_le : min (1 / 4) (deltaParam p / (8 * (1 + deltaParam p))) ≤
        deltaParam p / (8 * (1 + deltaParam p)) := min_le_right _ _
    set ε := min (1 / 4) (deltaParam p / (8 * (1 + deltaParam p)))
    have hε_mul : (1 + deltaParam p) * ε ≤ deltaParam p / 8 := by
      have h1 := mul_le_mul_of_nonneg_left hε_le (by linarith : 0 ≤ 1 + deltaParam p)
      have h2 : (1 + deltaParam p) * (deltaParam p / (8 * (1 + deltaParam p))) =
          deltaParam p / 8 := by field_simp [(by linarith : 1 + deltaParam p ≠ 0)]
      linarith
    have hsq : 1 - 2 * ε ≤ (1 - ε) ^ 2 := by nlinarith [sq_nonneg ε]
    have hmul := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 1 + deltaParam p)
    nlinarith
  · positivity
  · have heq : 2 * (2 + deltaParam p) / deltaParam p * deltaParam p / 2 = 2 + deltaParam p := by
      field_simp [hδ.ne']
    linarith

/-- **Deterministic Core of Lemma 3.4** (`lem:4.2`, `Hu-Song-Zhou-11-4.tex:540-593`):
for $1 / 2 < p < 1$, $\epsilon \in (0, 1 / 2)$, and any trajectory $s : \mathbb{N} \to \mathbb{Z}$
with all level stopping times finite and $s \in D_n^\epsilon \cap E_n^\epsilon$ for all
sufficiently large $n$, there exists $M \ge 1$ such that for all $m > M$ and all $k \ge 2$,
$s \in C_m^k \iff s \in B_m^k$ (and $1_{C_m^k}(s) = 1_{B_m^k}(s)$). -/
theorem eventually_mem_eventC_iff_mem_eventB_of_eventually_D_inter_E {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {s : ℕ → ℤ}
    (hne : ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty)
    (hDE : ∀ᶠ n in atTop, s ∈ eventD p ε n ∩ eventE p ε n) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, M < m → ∀ k : ℕ, 2 ≤ k →
      (s ∈ eventC m k ↔ s ∈ eventB m k) ∧
      (eventC m k).indicator (1 : (ℕ → ℤ) → ℝ) s =
        (eventB m k).indicator (1 : (ℕ → ℤ) → ℝ) s := by
  obtain ⟨N', hN'⟩ := eventually_atTop.mp hDE
  obtain ⟨M', _, hM'⟩ := exists_large_m_log_bound hp hp1 hε0 hε1
  have hlam : 0 < lambdaParam p := lambdaParam_pos hp hp1
  let M : ℕ := max M' (max N' 1)
  have hpart1 : ∀ m : ℕ, M < m → ∀ k : ℕ, 2 ≤ k →
      s ∈ eventC m k → s ∈ eventATildeClosed m (k + 1) := by
    intro m hmM k hk hCk
    have hm1 : 1 ≤ m := by omega
    have hmM' : M' ≤ m := le_trans (le_max_left M' _) hmM.le
    have hmN' : N' < m := lt_of_le_of_lt (le_trans (le_max_left N' 1) (le_max_right M' _)) hmM
    have hTm1_ge : m ≤ timeT m 1 s := by
      have := maxLocalTime_timeT_one_eq hm1 (hne m hm1 1)
      have := maxLocalTime_le_self s (timeT m 1 s); omega
    have hTnext_gt : timeT m 1 s < timeT (m + 1) 1 s := by
      have hC1 := eventC_one_of_nonempty hm1 (hne (m + 1) (by omega) 1)
      rwa [eventC_def, Set.mem_ofPred_eq] at hC1
    have hT1_lt_Tk := timeT_strictMono_of_nonempty hm1 (hne m hm1 k) (by omega : 1 < k) le_rfl
    have hexp_le_Tm1 : Real.exp ((m : ℝ) / (4 * lambdaParam p)) ≤ (timeT m 1 s : ℝ) := by
      have hD1 := (hN' (timeT m 1 s) (by omega)).1
      rw [eventD_def, Set.mem_ofPred_eq] at hD1
      have hup := hD1.2
      rw [maxLocalTime_timeT_one_eq hm1 (hne m hm1 1)] at hup
      have hlog_ge : (m : ℝ) / (4 * lambdaParam p) ≤ Real.log (timeT m 1 s : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hnn : 0 ≤ Real.log (timeT m 1 s : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ timeT m 1 s))
        nlinarith
      exact (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log (Nat.cast_pos.mpr (by omega)))
    have hTnext_le := timeT_next_le_exp_of_eventD hp hp1 hε1 (hne (m + 1) (by omega) 1)
      (hN' (timeT (m + 1) 1 s) (by omega)).1
    rw [eventATildeClosed, Set.mem_ofPred_eq, Nat.add_sub_cancel]
    intro t₂ ht₂_ge _ ht₂_lt r hr1 hr_le hst₂
    have ht₂_gt : timeT m k s < t₂ := (eq_or_lt_of_le ht₂_ge).elim
      (fun e ↦ absurd (by rw [locL_def, e]; exact hst₂)
        (locL_ne_of_lt hm1 (hne m hm1 k) hr1 (by omega) le_rfl).symm) id
    have hloc1 : m ≤ localTime s (s (timeT m k s)) (timeT m k s + m / 2) := by
      have heq := localTime_locL_eq_of_nonempty hm1 (hne m hm1 k) (by omega : 1 ≤ k) le_rfl
      rw [locL_def] at heq; exact heq.symm.le.trans (localTime_mono s _ (Nat.le_add_right _ _))
    have hloc2 : m ≤ localTime s (s t₂) (timeT m k s + m / 2) := by
      rw [hst₂]; have heq := localTime_locL_eq_of_nonempty hm1 (hne m hm1 k) hr1 (by omega)
      have htr := (timeT_strictMono_of_nonempty hm1 (hne m hm1 k) (by omega : r < k) le_rfl).le
      exact heq.symm.le.trans (localTime_mono s _ (by omega))
    have hCk_lt : timeT m k s < timeT (m + 1) 1 s := by
      rwa [eventC_def, Set.mem_ofPred_eq] at hCk
    exact false_of_close_thick_hits_on_E hp hp1 hε1 (hM' m hmM') (by omega) ht₂_gt ht₂_lt
      (by
        rw [hst₂, ← locL_def m k s]
        exact (locL_ne_of_lt hm1 (hne m hm1 k) hr1 (by omega) le_rfl).symm)
      (hexp_le_Tm1.trans (by exact_mod_cast hT1_lt_Tk.le))
      ((by exact_mod_cast (show timeT m k s ≤ timeT (m + 1) 1 s from le_of_lt hCk_lt) :
        (timeT m k s : ℝ) ≤ (timeT (m + 1) 1 s : ℝ)).trans hTnext_le)
      (hN' (timeT m k s + m / 2) (by omega)).2 hloc1 hloc2
  have hpart2 : ∀ m : ℕ, M < m → ∀ k : ℕ, 1 ≤ k → s ∈ eventB m k → s ∈ eventC m k := by
    intro m hmM k; have hm1 : 1 ≤ m := by omega
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ hB
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact eventC_one_of_nonempty hm1 (hne (m + 1) (by omega) 1)
      · rw [eventB_succ m hk_pos, Set.mem_inter_iff] at hB
        have hCk := ih hk_pos hB.1
        have hAT : s ∈ eventATildeClosed m (k + 1) :=
          (eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos)).elim
            (fun h ↦ by subst h; simp [eventATildeClosed_two]) (fun hk2 ↦ hpart1 m hmM k hk2 hCk)
        exact (mem_eventC_succ_iff hm1 hk_pos (hne m hm1 (k + 1))
          (hne (m + 1) (by omega) 1)).mpr ⟨hCk, hB.2, hAT⟩
  refine ⟨M, le_trans (le_max_right N' 1) (le_max_right M' _), fun m hmM k hk ↦ ?_⟩
  have hiff : s ∈ eventC m k ↔ s ∈ eventB m k :=
    ⟨fun hC ↦ (eventC_subset_eventB_inter_eventBTilde (by omega) (by omega)
        (hne m (by omega) k) (hne (m + 1) (by omega) 1) hC).1, hpart2 m hmM k (by omega)⟩
  refine ⟨hiff, ?_⟩
  by_cases hC : s ∈ eventC m k
  · rw [Set.indicator_of_mem hC, Set.indicator_of_mem (hiff.mp hC)]
  · rw [Set.indicator_of_notMem hC, Set.indicator_of_notMem (mt hiff.mpr hC)]

/-- **Lemma 3.4** (`lem:4.2`, `Hu-Song-Zhou-11-4.tex:540-593`):
almost surely, there exists $M = M(\omega) \in \mathbb{Z}^+$ such that for all $m > M$ and
all $k \ge 2$, $1_{C_m^k}(\omega) = 1_{B_m^k}(\omega)$. -/
theorem lem_3_4_eventually_eventC_iff_eventB_ae {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    ∀ᵐ s ∂walkLaw0 p, ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, M < m → ∀ k : ℕ, 2 ≤ k →
      (s ∈ eventC m k ↔ s ∈ eventB m k) ∧
      (eventC m k).indicator (1 : (ℕ → ℤ) → ℝ) s =
        (eventB m k).indicator (1 : (ℕ → ℤ) → ℝ) s := by
  have hp0 : 0 < (p : ℝ) := by linarith
  obtain ⟨ε, _, hε0, hε1, hεδ, _, _⟩ := exists_thickPoint_params hp hp1
  filter_upwards [ae_nonempty_visitedAtLeastCount_ge hp0 hp1 (ne_of_gt hp) 0,
    lem_3_3_eventually_eventD_inter_eventE_ae hp hp1 hε0 (by linarith) hεδ] with s hne hDE
  exact eventually_mem_eventC_iff_mem_eventB_of_eventually_D_inter_E hp hp1 hε0 hε1 hne hDE

end Papers.arxiv_2511_02316
