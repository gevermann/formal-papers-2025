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

public import Papers.arxiv_2511_02316.Defs

/-!
# Level Stopping Times $T_m^k$, Hit Locations $L_m^k$, and Filtration Events

This module formalizes the level stopping times $T_m^k$, hit locations $L_m^k = S_{T_m^k}$,
filtration events $A_m^k, \widetilde{A}_m^k, B_m^k, \widetilde{B}_m^k, C_m^k, \widetilde{C}_m^k$,
level favorite-site maxima $\mathcal{G}_m$, thick-point events $D_n^\epsilon, E_n^\epsilon, K_m$,
thick-pair counters $\mathrm{F}_n, \mathrm{F}_{n,\tilde{n}}$, thresholds $I_m, J_m$, and post-$n$
hitting offsets $\mathrm{H}_A(n)$ from Sections 2–3 of Guangshuo Zhou, Zechun Hu, and Renming Song,
*Favorite sites of one-dimensional asymmetric simple random walk* (`arXiv:2511.02316v1`).

## Main declarations

* `Papers.«arxiv-2511.02316».visitedAtLeastSet`, `Papers.«arxiv-2511.02316».visitedAtLeastFinset`,
  `Papers.«arxiv-2511.02316».visitedAtLeastCount`: sites visited at least $m$ times by time $n$.
* `Papers.«arxiv-2511.02316».stoppingTimeT`, `Papers.«arxiv-2511.02316».timeT`,
  `Papers.«arxiv-2511.02316».locL`: stopping times $T_m^k$ and locations $L_m^k = S_{T_m^k}$.
* `Papers.«arxiv-2511.02316».eventA`, `Papers.«arxiv-2511.02316».eventATilde`,
  `Papers.«arxiv-2511.02316».eventB`, `Papers.«arxiv-2511.02316».eventBTilde`,
  `Papers.«arxiv-2511.02316».eventC`, `Papers.«arxiv-2511.02316».eventCExists`,
  `Papers.«arxiv-2511.02316».eventCTilde`, `Papers.«arxiv-2511.02316».maxFavAtLevel`: events
  (2.5)–(2.7), monotone excursion events $\widetilde{C}_m^j$, and level maxima $\mathcal{G}_m$.
* `Papers.«arxiv-2511.02316».eventD`, `Papers.«arxiv-2511.02316».thickPairCountTwo`,
  `Papers.«arxiv-2511.02316».thickPairCount`, `Papers.«arxiv-2511.02316».eventE`,
  `Papers.«arxiv-2511.02316».eventK`, `Papers.«arxiv-2511.02316».upperThresholdI`,
  `Papers.«arxiv-2511.02316».lowerThresholdJ`, `Papers.«arxiv-2511.02316».hittingOffsetH`:
  thick-point events $D_n^\epsilon, E_n^\epsilon, K_m$, counters
  $\mathrm{F}_n, \mathrm{F}_{n,\tilde{n}}$, thresholds $I_m, J_m$, and hitting offset
  $\mathrm{H}_A(n)$ from Section 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_02316

/-! ### 1. Sites visited at least $m$ times -/

/-- Set of sites visited at least $m$ times by time $n$:
$\{z \in \mathbb{Z} : \xi(z, n) \ge m\}$. -/
def visitedAtLeastSet (s : ℕ → ℤ) (m n : ℕ) : Set ℤ :=
  {z : ℤ | m ≤ localTime s z n}

/-- Finset of sites in $\{S_1, \dots, S_n\}$ visited at least $m$ times by time $n$. -/
def visitedAtLeastFinset (s : ℕ → ℤ) (m n : ℕ) : Finset ℤ :=
  ((Finset.Ioc 0 n).image s).filter fun z ↦ m ≤ localTime s z n

/-- Cardinality $\#\{z \in \mathbb{Z} : \xi(z, n) \ge m\}$ for $m \ge 1$. -/
def visitedAtLeastCount (s : ℕ → ℤ) (m n : ℕ) : ℕ :=
  (visitedAtLeastFinset s m n).card

theorem visitedAtLeastCount_def (s : ℕ → ℤ) (m n : ℕ) :
    visitedAtLeastCount s m n = (visitedAtLeastFinset s m n).card := by rfl

theorem coe_visitedAtLeastFinset {s : ℕ → ℤ} {m n : ℕ} (hm : 1 ≤ m) :
    (visitedAtLeastFinset s m n : Set ℤ) = visitedAtLeastSet s m n := by
  ext z
  simp only [visitedAtLeastFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_image,
    visitedAtLeastSet, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro hmz
  exact pos_localTime_iff.mp (lt_of_lt_of_le hm hmz)

theorem visitedAtLeastCount_eq_ncard {s : ℕ → ℤ} {m n : ℕ} (hm : 1 ≤ m) :
    visitedAtLeastCount s m n = (visitedAtLeastSet s m n).ncard := by
  rw [visitedAtLeastCount, ← coe_visitedAtLeastFinset hm, Set.ncard_coe_finset]

@[simp]
theorem visitedAtLeastFinset_zero (s : ℕ → ℤ) (m : ℕ) :
    visitedAtLeastFinset s m 0 = ∅ := by
  simp [visitedAtLeastFinset]

@[simp]
theorem visitedAtLeastCount_zero (s : ℕ → ℤ) (m : ℕ) :
    visitedAtLeastCount s m 0 = 0 := by
  simp [visitedAtLeastCount]

theorem visitedAtLeastFinset_congr {s₁ s₂ : ℕ → ℤ} {m n : ℕ}
    (h : ∀ k ≤ n, s₁ k = s₂ k) : visitedAtLeastFinset s₁ m n = visitedAtLeastFinset s₂ m n := by
  ext z
  simp only [visitedAtLeastFinset, Finset.mem_filter, Finset.mem_image, localTime_congr h]
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, (h k (Finset.mem_Ioc.mp hk).2).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, h k (Finset.mem_Ioc.mp hk).2⟩

theorem visitedAtLeastCount_congr {s₁ s₂ : ℕ → ℤ} {m n : ℕ}
    (h : ∀ k ≤ n, s₁ k = s₂ k) : visitedAtLeastCount s₁ m n = visitedAtLeastCount s₂ m n := by
  simp only [visitedAtLeastCount, visitedAtLeastFinset_congr h]

theorem measurable_visitedAtLeastCount_piLE (m : ℕ) {n N : ℕ} (hn : n ≤ N) :
    Measurable[Filtration.piLE N] (fun s : ℕ → ℤ ↦ visitedAtLeastCount s m n) :=
  measurable_piLE_of_eqOn_Iic fun _ _ h ↦
    visitedAtLeastCount_congr fun k hk ↦ h k (le_trans hk hn)

theorem visitedAtLeastFinset_mono {s : ℕ → ℤ} {m : ℕ} :
    Monotone (visitedAtLeastFinset s m) := by
  intro n₁ n₂ hn z hz
  simp only [visitedAtLeastFinset, Finset.mem_filter, Finset.mem_image] at hz ⊢
  rcases hz with ⟨⟨k, hk, rfl⟩, hloc⟩
  exact ⟨⟨k, Finset.Ioc_subset_Ioc_right hn hk, rfl⟩, le_trans hloc (localTime_mono s (s k) hn)⟩

theorem visitedAtLeastCount_mono (s : ℕ → ℤ) (m : ℕ) :
    Monotone (visitedAtLeastCount s m) :=
  fun _ _ hn ↦ Finset.card_le_card (visitedAtLeastFinset_mono hn)

theorem mem_visitedAtLeastFinset_iff {s : ℕ → ℤ} {m n : ℕ} (hm : 1 ≤ m) {z : ℤ} :
    z ∈ visitedAtLeastFinset s m n ↔ m ≤ localTime s z n := by
  rw [← Finset.mem_coe, coe_visitedAtLeastFinset hm]
  rfl

theorem visitedAtLeastFinset_succ {s : ℕ → ℤ} {m n : ℕ} (hm : 1 ≤ m) :
    visitedAtLeastFinset s m (n + 1) =
      if m ≤ localTime s (s (n + 1)) (n + 1) then
        insert (s (n + 1)) (visitedAtLeastFinset s m n)
      else visitedAtLeastFinset s m n := by
  ext z
  rw [mem_visitedAtLeastFinset_iff hm]
  split_ifs with h
  · simp only [Finset.mem_insert, mem_visitedAtLeastFinset_iff hm]
    constructor
    · intro hloc
      by_cases hzn : z = s (n + 1)
      · exact Or.inl hzn
      · right
        rw [localTime_succ, ite_eq_right (Ne.symm hzn), add_zero] at hloc
        exact hloc
    · rintro (rfl | hloc)
      · exact h
      · exact le_trans hloc (localTime_mono s z (Nat.le_succ n))
  · rw [mem_visitedAtLeastFinset_iff hm]
    constructor
    · intro hloc
      have hzn : z ≠ s (n + 1) := fun heq ↦ h (heq ▸ hloc)
      rw [localTime_succ, ite_eq_right (Ne.symm hzn), add_zero] at hloc
      exact hloc
    · intro hloc
      exact le_trans hloc (localTime_mono s z (Nat.le_succ n))

theorem visitedAtLeastCount_succ_le {s : ℕ → ℤ} {m n : ℕ} (hm : 1 ≤ m) :
    visitedAtLeastCount s m (n + 1) ≤ visitedAtLeastCount s m n + 1 := by
  rw [visitedAtLeastCount, visitedAtLeastCount, visitedAtLeastFinset_succ hm]
  split_ifs
  · exact Finset.card_insert_le _ _
  · exact Nat.le_succ _

theorem visitedAtLeastFinset_eq_empty_iff_maxLocalTime_lt {s : ℕ → ℤ} {m n : ℕ} (hm : 1 ≤ m) :
    visitedAtLeastFinset s m n = ∅ ↔ maxLocalTime s n < m := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_visitedAtLeastFinset_iff hm, not_le]
  constructor
  · intro h
    by_contra! hle
    obtain ⟨z, hz⟩ := exists_localTime_eq_maxLocalTime s n
    exact not_le_of_gt (h z) (hz.symm ▸ hle)
  · intro h z
    exact lt_of_le_of_lt (localTime_le_maxLocalTime s z n) h

theorem visitedAtLeastCount_pos_iff_le_maxLocalTime {s : ℕ → ℤ} {m n : ℕ} (hm : 1 ≤ m) :
    0 < visitedAtLeastCount s m n ↔ m ≤ maxLocalTime s n := by
  rw [visitedAtLeastCount, Finset.card_pos, Finset.nonempty_iff_ne_empty, Ne,
    visitedAtLeastFinset_eq_empty_iff_maxLocalTime_lt hm, not_lt]

/-! ### 2. Stopping times $T_m^k$, locations $L_m^k$, and discrete step properties -/

/-- Stopping time $T_m^k$ in `WithTop ℕ` (Section 2, p. 4):
$T_m^0 := 0$ and
$T_m^k := \inf\{n > T_m^{k-1} : \#\{z \in \mathbb{Z} : \xi(z, n) \ge m\} = k\}$. -/
def stoppingTimeT (m : ℕ) : ℕ → (ℕ → ℤ) → WithTop ℕ
  | 0, _ => (0 : ℕ)
  | k + 1, s =>
    match stoppingTimeT m k s with
    | ⊤ => ⊤
    | (t : ℕ) =>
      by
        classical
        exact if h : ∃ n : ℕ, t < n ∧ visitedAtLeastCount s m n = k + 1 then
          (Nat.find h : ℕ)
        else ⊤

/-- Natural-number realization of $T_m^k$:
$T_m^0 := 0$ and
$T_m^k := \inf\{n > T_m^{k-1} : \#\{z \in \mathbb{Z} : \xi(z, n) \ge m\} = k\}$. -/
def timeT (m : ℕ) : ℕ → (ℕ → ℤ) → ℕ
  | 0, _ => 0
  | k + 1, s => sInf {n : ℕ | timeT m k s < n ∧ visitedAtLeastCount s m n = k + 1}

@[simp]
theorem stoppingTimeT_zero (m : ℕ) (s : ℕ → ℤ) : stoppingTimeT m 0 s = (0 : ℕ) := by rfl

theorem stoppingTimeT_succ (m k : ℕ) (s : ℕ → ℤ) :
    stoppingTimeT m (k + 1) s =
      match stoppingTimeT m k s with
      | ⊤ => ⊤
      | (t : ℕ) =>
        by
          classical
          exact if h : ∃ n : ℕ, t < n ∧ visitedAtLeastCount s m n = k + 1 then
            (Nat.find h : ℕ)
          else ⊤ := by rfl

@[simp]
theorem timeT_zero (m : ℕ) (s : ℕ → ℤ) : timeT m 0 s = 0 := by rfl

theorem timeT_succ (m k : ℕ) (s : ℕ → ℤ) :
    timeT m (k + 1) s = sInf {n : ℕ | timeT m k s < n ∧ visitedAtLeastCount s m n = k + 1} := by
  rfl

/-- Hit location $L_m^k := S_{T_m^k}$ of the $k$-th site visited at least $m$ times
(Section 2, p. 4). -/
def locL (m k : ℕ) (s : ℕ → ℤ) : ℤ :=
  s (timeT m k s)

theorem locL_def (m k : ℕ) (s : ℕ → ℤ) : locL m k s = s (timeT m k s) := by rfl

/-- Discrete intermediate value lemma for unit-step sequences starting at $0$:
if $f(0) = 0$ and $f(n+1) \le f(n) + 1$, then at $t = \inf\{n \mid k \le f(n)\}$
(when nonempty) we have $f(t) = k$ and $f(n) < k$ for all $n < t$. -/
theorem sInf_apply_eq_of_unit_step {f : ℕ → ℕ} (h0 : f 0 = 0)
    (hstep : ∀ n : ℕ, f (n + 1) ≤ f n + 1) {k : ℕ} (hne : {n : ℕ | k ≤ f n}.Nonempty) :
    f (sInf {n : ℕ | k ≤ f n}) = k ∧ ∀ n < sInf {n : ℕ | k ≤ f n}, f n < k := by
  set t := sInf {n : ℕ | k ≤ f n}
  have ht_mem : k ≤ f t := Nat.sInf_mem hne
  have hlt : ∀ n < t, f n < k := fun n hn ↦
    not_le.mp fun hle ↦ not_le_of_gt hn (Nat.sInf_le hle)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have ht0 : t = 0 := Nat.le_zero.mp (Nat.sInf_le (Nat.zero_le (f 0)))
    exact ⟨ht0 ▸ h0, hlt⟩
  · have ht_pos : 0 < t := by
      by_contra! ht0
      have ht_eq : t = 0 := Nat.le_zero.mp ht0
      rw [ht_eq, h0] at ht_mem
      omega
    have hprev : f (t - 1) < k := hlt (t - 1) (Nat.sub_lt ht_pos Nat.zero_lt_one)
    have hsucc : f t ≤ f (t - 1) + 1 := by
      simpa only [Nat.sub_add_cancel ht_pos] using hstep (t - 1)
    exact ⟨by omega, hlt⟩

/-- For $m \ge 1$, whenever $\{n \mid k \le \mathrm{visitedAtLeastCount}\ s\ m\ n\}$ is nonempty,
`timeT m k s` coincides with $\inf\{n \mid k \le \mathrm{visitedAtLeastCount}\ s\ m\ n\}$ and
attains exact count $k$. -/
theorem timeT_eq_sInf_and_count_eq {s : ℕ → ℤ} {m : ℕ} (hm : 1 ≤ m) :
    ∀ {k : ℕ}, {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty →
      timeT m k s = sInf {n : ℕ | k ≤ visitedAtLeastCount s m n} ∧
      visitedAtLeastCount s m (timeT m k s) = k ∧
      ∀ n < timeT m k s, visitedAtLeastCount s m n < k
  | 0, _ => by simp
  | k + 1, hne => by
    have hne_k : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty := by
      rcases hne with ⟨N, hN⟩; exact ⟨N, le_trans (Nat.le_succ k) hN⟩
    obtain ⟨ih_eq, ih_val, ih_lt⟩ := timeT_eq_sInf_and_count_eq hm (k := k) hne_k
    obtain ⟨hval_succ, hlt_succ⟩ := sInf_apply_eq_of_unit_step
      (visitedAtLeastCount_zero s m) (fun n ↦ visitedAtLeastCount_succ_le hm) hne
    set t := sInf {n : ℕ | k + 1 ≤ visitedAtLeastCount s m n}
    have htk_lt_t : timeT m k s < t := by
      by_contra! hle
      have := visitedAtLeastCount_mono s m hle
      omega
    have ht_in : t ∈ {n : ℕ | timeT m k s < n ∧ visitedAtLeastCount s m n = k + 1} :=
      ⟨htk_lt_t, hval_succ⟩
    have h_eq : timeT m (k + 1) s = t := by
      rw [timeT_succ]
      apply le_antisymm
      · exact Nat.sInf_le ht_in
      · apply le_csInf ⟨t, ht_in⟩
        rintro n ⟨_, hfn⟩
        exact Nat.sInf_le (by omega : k + 1 ≤ visitedAtLeastCount s m n)
    exact ⟨h_eq, h_eq ▸ hval_succ, h_eq ▸ hlt_succ⟩

/-! ### 3. Filtration events $A_m^k, \widetilde{A}_m^k, B_m^k, \widetilde{B}_m^k, C_m^k,
\widetilde{C}_m^k$ (Section 2, pp. 4–5 and Section 3, p. 5) -/

/-- Event $A_m^k$ (Section 2, p. 4):
for $k = 1$, $A_m^1$ is the sure event (Section 3, line 689);
for $k \ge 2$, the walk does not hit $\{L_m^1, \dots, L_m^{k-2}\}$ during
$[T_m^{k-1} + m/2, T_m^k \wedge T_{m+1}^1]$ and does not hit $L_m^{k-1}$ during
$(T_m^{k-1}, T_m^k \wedge T_{m+1}^1]$. -/
def eventA (m k : ℕ) : Set (ℕ → ℤ) :=
  if k ≤ 1 then Set.univ
  else
    {s : ℕ → ℤ |
      (∀ n : ℕ, (timeT m (k - 1) s : ℝ) + (m : ℝ) / 2 ≤ (n : ℝ) →
        n ≤ min (timeT m k s) (timeT (m + 1) 1 s) →
        ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → s n ≠ locL m j s) ∧
      (∀ n : ℕ, timeT m (k - 1) s < n →
        n ≤ min (timeT m k s) (timeT (m + 1) 1 s) →
        s n ≠ locL m (k - 1) s)}

theorem eventA_def (m k : ℕ) :
    eventA m k =
      if k ≤ 1 then Set.univ
      else
        {s : ℕ → ℤ |
          (∀ n : ℕ, (timeT m (k - 1) s : ℝ) + (m : ℝ) / 2 ≤ (n : ℝ) →
            n ≤ min (timeT m k s) (timeT (m + 1) 1 s) →
            ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → s n ≠ locL m j s) ∧
          (∀ n : ℕ, timeT m (k - 1) s < n →
            n ≤ min (timeT m k s) (timeT (m + 1) 1 s) →
            s n ≠ locL m (k - 1) s)} := by rfl

@[simp]
theorem eventA_one (m : ℕ) : eventA m 1 = Set.univ := by
  simp [eventA]

/-- Event $\widetilde{A}_m^k$ (Section 2, p. 4):
the walk does not hit $\{L_m^1, \dots, L_m^{k-2}\}$ during
$[T_m^{k-1}, (T_m^{k-1} + m/2) \wedge T_m^k \wedge T_{m+1}^1)$. -/
def eventATilde (m k : ℕ) : Set (ℕ → ℤ) :=
  {s : ℕ → ℤ |
    ∀ n : ℕ, timeT m (k - 1) s ≤ n →
      (n : ℝ) < min ((timeT m (k - 1) s : ℝ) + (m : ℝ) / 2)
        (min (timeT m k s : ℝ) (timeT (m + 1) 1 s : ℝ)) →
      ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → s n ≠ locL m j s}

theorem eventATilde_def (m k : ℕ) :
    eventATilde m k =
      {s : ℕ → ℤ |
        ∀ n : ℕ, timeT m (k - 1) s ≤ n →
          (n : ℝ) < min ((timeT m (k - 1) s : ℝ) + (m : ℝ) / 2)
            (min (timeT m k s : ℝ) (timeT (m + 1) 1 s : ℝ)) →
          ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → s n ≠ locL m j s} := by rfl

@[simp]
theorem eventATilde_two (m : ℕ) : eventATilde m 2 = Set.univ := by
  ext s; simp only [eventATilde, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro n _ _ j hj1 hj0; omega

/-- Event $B_m^k := A_m^1 \cap \cdots \cap A_m^k$ (Equation (2.5)). -/
def eventB (m k : ℕ) : Set (ℕ → ℤ) :=
  ⋂ j ∈ Set.Icc 1 k, eventA m j

theorem eventB_def (m k : ℕ) :
    eventB m k = ⋂ j ∈ Set.Icc 1 k, eventA m j := by rfl

/-- Event $\widetilde{B}_m^k := \widetilde{A}_m^2 \cap \cdots \cap \widetilde{A}_m^k$
(Equation (2.5)). -/
def eventBTilde (m k : ℕ) : Set (ℕ → ℤ) :=
  ⋂ j ∈ Set.Icc 2 k, eventATilde m j

theorem eventBTilde_def (m k : ℕ) :
    eventBTilde m k = ⋂ j ∈ Set.Icc 2 k, eventATilde m j := by rfl

/-- Event $C_m^k := \{T_m^k < T_{m+1}^1\}$ (Equation (2.6)). -/
def eventC (m k : ℕ) : Set (ℕ → ℤ) :=
  {s : ℕ → ℤ | timeT m k s < timeT (m + 1) 1 s}

theorem eventC_def (m k : ℕ) :
    eventC m k = {s : ℕ → ℤ | timeT m k s < timeT (m + 1) 1 s} := by rfl

/-- Characterization of $C_m^k$ by existence of a time $n$ with $\#\mathcal{K}(n) = k$ and
$\xi(n) = m$ (Equation (2.6)). -/
def eventCExists (m k : ℕ) : Set (ℕ → ℤ) :=
  {s : ℕ → ℤ | ∃ n : ℕ, favoriteSiteCount s n = k ∧ maxLocalTime s n = m}

theorem eventCExists_def (m k : ℕ) :
    eventCExists m k =
      {s : ℕ → ℤ | ∃ n : ℕ, favoriteSiteCount s n = k ∧ maxLocalTime s n = m} := by rfl

/-- Event $\widetilde{C}_m^j := \{S_n > S_{T_m^{j-1}} \text{ for all } n \in (T_m^{j-1}, T_m^j]\}$
used in the proof of Theorem 1.1 (Section 3, line 323). -/
def eventCTilde (m j : ℕ) : Set (ℕ → ℤ) :=
  {s : ℕ → ℤ | ∀ n : ℕ, timeT m (j - 1) s < n → n ≤ timeT m j s →
    s (timeT m (j - 1) s) < s n}

theorem eventCTilde_def (m j : ℕ) :
    eventCTilde m j =
      {s : ℕ → ℤ | ∀ n : ℕ, timeT m (j - 1) s < n → n ≤ timeT m j s →
        s (timeT m (j - 1) s) < s n} := by rfl

/-- Level maximum $\mathcal{G}_m := \sup\{k : T_m^k < T_{m+1}^1\}$ of favorite sites at local-time
level $m$ (Section 3, line 602). -/
def maxFavAtLevel (m : ℕ) (s : ℕ → ℤ) : ℕ :=
  visitedAtLeastCount s m (timeT (m + 1) 1 s - 1)

theorem maxFavAtLevel_def (m : ℕ) (s : ℕ → ℤ) :
    maxFavAtLevel m s = visitedAtLeastCount s m (timeT (m + 1) 1 s - 1) := by rfl

theorem eventB_succ (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    eventB m (k + 1) = eventB m k ∩ eventA m (k + 1) := by
  ext s
  simp only [eventB, Set.mem_iInter, Set.mem_Icc, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun j ⟨hj1, hjk⟩ ↦ h j ⟨hj1, le_trans hjk (Nat.le_succ k)⟩,
      h (k + 1) ⟨ by omega, le_rfl ⟩⟩
  · rintro ⟨h1, h2⟩ j ⟨hj1, hjk1⟩
    rcases eq_or_lt_of_le hjk1 with rfl | hlt
    · exact h2
    · exact h1 j ⟨hj1, Nat.le_of_lt_succ hlt⟩

theorem eventBTilde_succ (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    eventBTilde m (k + 1) = eventBTilde m k ∩ eventATilde m (k + 1) := by
  ext s
  simp only [eventBTilde, Set.mem_iInter, Set.mem_Icc, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun j ⟨hj2, hjk⟩ ↦ h j ⟨hj2, le_trans hjk (Nat.le_succ k)⟩,
      h (k + 1) ⟨by omega, le_rfl⟩⟩
  · rintro ⟨h1, h2⟩ j ⟨hj2, hjk1⟩
    rcases eq_or_lt_of_le hjk1 with rfl | hlt
    · exact h2
    · exact h1 j ⟨hj2, Nat.le_of_lt_succ hlt⟩

/-! ### 4. Thick-point events $D_n^\epsilon, E_n^\epsilon, K_m$ and counters $\mathrm{F}_n,
\mathrm{F}_{n,\tilde{n}}$ (Section 3, pp. 6–10) -/

/-- Event $D_n^\epsilon := \{(1 - \epsilon/2)\lambda \log n \le \xi(n) \le
2(1 + \epsilon/2)\lambda \log n\}$ (Section 3, line 372). -/
def eventD (p : ℝ) (ε : ℝ) (n : ℕ) : Set (ℕ → ℤ) :=
  {s : ℕ → ℤ |
    (1 - ε / 2) * lambdaParam p * Real.log n ≤ (maxLocalTime s n : ℝ) ∧
      (maxLocalTime s n : ℝ) ≤ 2 * (1 + ε / 2) * lambdaParam p * Real.log n}

theorem eventD_def (p : ℝ) (ε : ℝ) (n : ℕ) :
    eventD p ε n =
      {s : ℕ → ℤ |
        (1 - ε / 2) * lambdaParam p * Real.log n ≤ (maxLocalTime s n : ℝ) ∧
          (maxLocalTime s n : ℝ) ≤ 2 * (1 + ε / 2) * lambdaParam p * Real.log n} := by rfl

/-- Predicate that neither $S_i$ nor $S_j$ appears in the open time slice $S_{(i, j)}$. -/
def notInOpenSlice (s : ℕ → ℤ) (i j : ℕ) : Prop :=
  ∀ k : ℕ, i < k → k < j → s k ≠ s i ∧ s k ≠ s j

theorem notInOpenSlice_def (s : ℕ → ℤ) (i j : ℕ) :
    notInOpenSlice s i j ↔ ∀ k : ℕ, i < k → k < j → s k ≠ s i ∧ s k ≠ s j := Iff.rfl

/-- Two-parameter thick-point pair counter $\mathrm{F}_{n, \tilde{n}}$ (Section 3, line 488). -/
def thickPairCountTwo (p : ℝ) (ε : ℝ) (n : ℕ) (nTilde : ℝ) (s : ℕ → ℤ) : ℕ := by
  classical
  exact ∑ i ∈ Finset.Icc 1 n,
    ∑ j ∈ (Finset.Icc (i + 1) n).filter
        (fun j : ℕ ↦ (j : ℝ) ≤ (i : ℝ) + 2 * lambdaParam p * Real.log n),
      if (1 - ε) * lambdaParam p * Real.log nTilde ≤
          (min (localTime s (s i) n) (localTime s (s j) n) : ℝ) ∧
          notInOpenSlice s i j ∧ s i ≠ s j then 1 else 0

theorem thickPairCountTwo_def (p : ℝ) (ε : ℝ) (n : ℕ) (nTilde : ℝ) (s : ℕ → ℤ) :
    thickPairCountTwo p ε n nTilde s = by
      classical
      exact ∑ i ∈ Finset.Icc 1 n,
        ∑ j ∈ (Finset.Icc (i + 1) n).filter
            (fun j : ℕ ↦ (j : ℝ) ≤ (i : ℝ) + 2 * lambdaParam p * Real.log n),
          if (1 - ε) * lambdaParam p * Real.log nTilde ≤
              (min (localTime s (s i) n) (localTime s (s j) n) : ℝ) ∧
              notInOpenSlice s i j ∧ s i ≠ s j then 1 else 0 := by rfl

/-- Thick-point pair counter $\mathrm{F}_n = \mathrm{F}_{n, n}$ (Section 3, line 380). -/
def thickPairCount (p : ℝ) (ε : ℝ) (n : ℕ) (s : ℕ → ℤ) : ℕ :=
  thickPairCountTwo p ε n n s

theorem thickPairCount_def (p : ℝ) (ε : ℝ) (n : ℕ) (s : ℕ → ℤ) :
    thickPairCount p ε n s = thickPairCountTwo p ε n n s := by rfl

/-- Monotonicity of $\mathrm{F}_{n, \tilde{n}}$: for $k \le n$ and $\tilde{n} \le k$ (with
$0 \le (1-\epsilon)\lambda$ and $1 \le \tilde{n}$), $\mathrm{F}_k \le \mathrm{F}_{n, \tilde{n}}$
(Section 3, line 490). -/
theorem thickPairCount_le_thickPairCountTwo {p ε : ℝ} {k n : ℕ} {nTilde : ℝ} {s : ℕ → ℤ}
    (hlam : 0 ≤ lambdaParam p) (h1ε : 0 ≤ 1 - ε) (hkn : k ≤ n)
    (hnT_pos : 0 < nTilde) (hnT_le : nTilde ≤ (k : ℝ)) :
    thickPairCount p ε k s ≤ thickPairCountTwo p ε n nTilde s := by
  classical
  rw [thickPairCount, thickPairCountTwo, thickPairCountTwo]
  refine Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hkn) |>.trans ?_
  refine Finset.sum_le_sum fun i hi ↦ ?_
  refine (Finset.sum_le_sum_of_subset fun j hj ↦ ?_).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    refine ⟨⟨hj.1.1, le_trans hj.1.2 hkn⟩, hj.2.trans ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · linarith
    · have hlog : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hk_pos) (Nat.cast_le.mpr hkn)
      nlinarith
  · split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      refine ⟨?_, h1.2.1, h1.2.2⟩
      have hlog : Real.log nTilde ≤ Real.log (k : ℝ) := Real.log_le_log hnT_pos hnT_le
      have hmin : (min (localTime s (s i) k) (localTime s (s j) k) : ℝ) ≤
          (min (localTime s (s i) n) (localTime s (s j) n) : ℝ) := by
        exact_mod_cast min_le_min (localTime_mono s (s i) hkn) (localTime_mono s (s j) hkn)
      have hmul : (1 - ε) * lambdaParam p * Real.log nTilde ≤
          (1 - ε) * lambdaParam p * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg h1ε hlam)
      exact le_trans hmul (le_trans h1.1 hmin)
    · exact Nat.zero_le 1
    · exact le_rfl

/-- Event $E_n^\epsilon := \{\mathrm{F}_n = 0\}$ that no pair of $(1-\epsilon)\lambda \log n$-thick
sites occurs within time gap $2\lambda \log n$ before time $n$ (Section 3, line 376). -/
def eventE (p : ℝ) (ε : ℝ) (n : ℕ) : Set (ℕ → ℤ) :=
  {s : ℕ → ℤ | thickPairCount p ε n s = 0}

@[simp]
theorem mem_eventE_iff {p ε : ℝ} {n : ℕ} {s : ℕ → ℤ} :
    s ∈ eventE p ε n ↔ thickPairCount p ε n s = 0 := Iff.rfl

/-- Intersection event
$K_m := \bigcap_{n \ge \exp(m / (4\lambda))} (D_n^\epsilon \cap E_n^\epsilon)$
used in the proof of Theorem 1.2 (Section 3, line 606). -/
def eventK (p : ℝ) (ε : ℝ) (m : ℕ) : Set (ℕ → ℤ) :=
  ⋂ (n : ℕ) (_ : Real.exp ((m : ℝ) / (4 * lambdaParam p)) ≤ (n : ℝ)),
    (eventD p ε n ∩ eventE p ε n)

theorem eventK_def (p : ℝ) (ε : ℝ) (m : ℕ) :
    eventK p ε m =
      ⋂ (n : ℕ) (_ : Real.exp ((m : ℝ) / (4 * lambdaParam p)) ≤ (n : ℝ)),
        (eventD p ε n ∩ eventE p ε n) := by rfl

/-- Upper-bound threshold $I_m := \lfloor (1 + \epsilon)\theta \log m \rfloor$
(Section 3, line 612). -/
def upperThresholdI (p : ℝ) (ε : ℝ) (m : ℕ) : ℕ :=
  ⌊(1 + ε) * thetaParam p * Real.log m⌋₊

theorem upperThresholdI_def (p : ℝ) (ε : ℝ) (m : ℕ) :
    upperThresholdI p ε m = ⌊(1 + ε) * thetaParam p * Real.log m⌋₊ := by rfl

/-- Lower-bound threshold $J_m := \lfloor (1 - \epsilon)\theta \log m \rfloor$
(Equation (4.19), line 692). -/
def lowerThresholdJ (p : ℝ) (ε : ℝ) (m : ℕ) : ℕ :=
  ⌊(1 - ε) * thetaParam p * Real.log m⌋₊

theorem lowerThresholdJ_def (p : ℝ) (ε : ℝ) (m : ℕ) :
    lowerThresholdJ p ε m = ⌊(1 - ε) * thetaParam p * Real.log m⌋₊ := by rfl

/-- Post-$n$ hitting offset $\mathrm{H}_A(n) := \inf\{k \ge n : S_k \in A\} - n$ in
$\mathbb{N}_\infty$ (Section 3, line 664). -/
def hittingOffsetH (A : Set ℤ) (n : ℕ) (s : ℕ → ℤ) : WithTop ℕ := by
  classical
  exact if h : ∃ k : ℕ, n ≤ k ∧ s k ∈ A then ((Nat.find h - n : ℕ) : WithTop ℕ) else ⊤

@[simp]
theorem hittingOffsetH_eq_top_iff {A : Set ℤ} {n : ℕ} {s : ℕ → ℤ} :
    hittingOffsetH A n s = ⊤ ↔ ∀ k : ℕ, n ≤ k → s k ∉ A := by
  classical
  rw [hittingOffsetH]
  split_ifs with h
  · constructor
    · intro htop; exact absurd htop (WithTop.coe_ne_top)
    · intro hall; obtain ⟨k, hnk, hsk⟩ := h; exact absurd hsk (hall k hnk)
  · constructor
    · intro _ k hnk hsk; exact h ⟨k, hnk, hsk⟩
    · intro _; rfl

@[simp]
theorem hittingOffsetH_lt_top_iff {A : Set ℤ} {n : ℕ} {s : ℕ → ℤ} :
    hittingOffsetH A n s < ⊤ ↔ ∃ k : ℕ, n ≤ k ∧ s k ∈ A := by
  rw [WithTop.lt_top_iff_ne_top, Ne, hittingOffsetH_eq_top_iff]
  push Not; rfl

end Papers.arxiv_2511_02316
