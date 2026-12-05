module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bora Bozkurt, Hasan Atalay Gunel, Mohaned
   Chraiti, Ibrahim Hokelek, Ali Gorcin, Ali Ghrayeb, "Theoretical and Experimental Assessment
   of Large Beam Codebook at mmWave Devices: How Much is Enough?", arXiv:2505.09162 (v1),
   https://arxiv.org/abs/2505.09162. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09162.URACoverage

/-!
# Codebook Refinement as a Set Cover Problem (`arXiv:2505.09162v1`, Sections IV and V)

This module formalizes Section IV and the experimental configuration instantiation of Section V
of Bozkurt et al. (`arXiv:2505.09162v1`):

* **Section IV-A (The ULA Case)**:
  * Continuous ULA coverage intervals $V_{\mathbf{w}_m} = [\phi_m + \mathrm{L}\Delta_{\phi_m},
    \phi_m + \mathrm{U}\Delta_{\phi_m}]$ and the continuous codebook refinement problem (Eq. (52)).
  * Discretized ULA coverage sets $\tilde{V}_{\mathbf{w}_m}$ on a sorted angular grid
    $\phi_1 \le \phi_2 \le \dots \le \phi_M$, the discrete set cover problem (Eq. (53)), and the
    **contiguous coverage property** (`ulaDiscreteCoverage_contiguous`).
  * **Algorithm 1** (`greedyULASetCover`, *Greedy Set Cover with Contiguous Coverage*):
    termination, soundness (`greedyULASetCover_isDiscreteULACover`), cardinality bound, and the
    end-to-end ULA refined-codebook array gain theorem (`ula_refined_codebook_gain_guarantee`).
* **Section IV-B (The URA Case)**:
  * Continuous 2D URA coverage rectangles $V_{\mathbf{w}_{l,m}}$ and the continuous 2D codebook
    refinement problem (Eq. (54)).
  * Discretized 2D URA coverage sets $\tilde{V}_{\mathbf{w}_{l,m}}$ on a sorted Cartesian grid
    $\tilde{V}_1 \times \tilde{V}_2$, the 2D set cover problem (Eq. (55)), and 2D contiguous
    rectangular coverage (`uraDiscreteCoverage_contiguous`).
  * **Algorithm 2** (`greedyURASetCover`, *Greedy Set Cover with Contiguous Two-Dimensional
    Coverage*): lexicographic minimum uncovered selection (minimum azimuth index $i$, then minimum
    elevation index $j$), greedy residual minimization
    $\arg\min_{l,m} |\tilde{V}_{\text{uncovered}} \setminus \tilde{V}_{\mathbf{w}_{l,m}}|$,
    termination, soundness (`greedyURASetCover_isDiscreteURACover`), cardinality bound, and the
    end-to-end URA refined-codebook array gain theorem (`ura_refined_codebook_gain_guarantee`).
* **Section V (Experimental Setup Instantiation)**:
  * Joint non-vacuity verification on the 4-antenna ULA and $4 \times 4$ (16-antenna) Sivers
    EVK02004 URA with 10-bit phase shifters at 25.1 GHz and $\gamma \in \{2, 3\}\text{ dB}$.
-/

@[expose] public section

namespace Papers.arxiv_2505_09162

open scoped BigOperators
open Real Finset Set

private theorem card_sdiff_lt_of_mem {α : Type*} [DecidableEq α] {s t : Finset α}
    {x : α} (hxs : x ∈ s) (hxt : x ∈ t) : (s \ t).card < s.card :=
  Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub =>
    (Finset.mem_sdiff.mp (hsub hxs)).2 hxt⟩

/-! ## Section IV-A: ULA Continuous and Discrete Set Cover Formulations (Eqs. (52)–(53)) -/

/-- The absolute angular coverage interval
$V_{\mathbf{w}_\theta} = [\theta + \mathrm{L}\Delta_\theta, \theta + \mathrm{U}\Delta_\theta]$
covered by a ULA steering vector centered at angle $\theta$ within loss threshold $\gamma$
(Section IV-A, Eq. (52)). -/
noncomputable def ulaCoverageInterval (N : ℕ) (d lam γ θ : ℝ) : Set ℝ :=
  Set.Icc (θ + ulaLowerDelta N d lam γ θ) (θ + ulaUpperDelta N d lam γ θ)

/-- Explicit arcsin form of `ulaCoverageInterval`:
$V_{\mathbf{w}_\theta} = [\arcsin(-r + \sin\theta), \arcsin(r + \sin\theta)]$. -/
theorem ulaCoverageInterval_eq_Icc_arcsin (N : ℕ) (d lam γ θ : ℝ) :
    ulaCoverageInterval N d lam γ θ =
      Set.Icc (Real.arcsin (-ulaSinRadius N d lam γ + Real.sin θ))
        (Real.arcsin (ulaSinRadius N d lam γ + Real.sin θ)) := by
  unfold ulaCoverageInterval
  rw [ulaLowerDelta_def, ulaUpperDelta_def]
  congr 1 <;> ring

/-- Membership in `ulaCoverageInterval N d lam γ θ` is equivalent to
$\vartheta - \theta \in [\mathrm{L}\Delta_\theta, \mathrm{U}\Delta_\theta]$. -/
theorem mem_ulaCoverageInterval_iff (N : ℕ) (d lam γ θ ϑ : ℝ) :
    ϑ ∈ ulaCoverageInterval N d lam γ θ ↔
      ϑ - θ ∈ Set.Icc (ulaLowerDelta N d lam γ θ) (ulaUpperDelta N d lam γ θ) := by
  unfold ulaCoverageInterval
  simp only [Set.mem_Icc]
  constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Every steering angle $\theta \in [-\pi/2, \pi/2]$ lies inside its own ULA coverage interval
$V_{\mathbf{w}_\theta}$. -/
theorem self_mem_ulaCoverageInterval {N : ℕ} (hN : 0 < N) {d lam γ θ : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hγ : 1 < γ)
    (hθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    θ ∈ ulaCoverageInterval N d lam γ θ := by
  rw [mem_ulaCoverageInterval_iff, sub_self]
  exact ulaLowerDelta_nonpos_and_ulaUpperDelta_nonneg hN hd hlam hγ hθ

/-- Feasibility predicate for the continuous ULA codebook refinement problem (Eq. (52)):
a binary selection indicator $a : \mathrm{Fin}\, M \to \{0, 1\}$ (represented by the active index
subset $S = \{m \mid a_m = 1\} \subseteq \mathrm{Fin}\, M$) covers the visibility range
$V = [\phi^{\min}, \phi^{\max}]$ when $V \subseteq \bigcup_{m \in S} V_{\mathbf{w}_m}$. -/
def IsContinuousULACover {M : ℕ} (N : ℕ) (d lam γ : ℝ) (φ : Fin M → ℝ)
    (V : Set ℝ) (S : Finset (Fin M)) : Prop :=
  V ⊆ ⋃ m ∈ S, ulaCoverageInterval N d lam γ (φ m)

/-- The discretized coverage subset $\tilde{V}_{\mathbf{w}_m} \subseteq \mathrm{Fin}\, M$ of the
$m$-th ULA candidate steering vector on a sampled angular grid
$\phi : \mathrm{Fin}\, M \to \mathbb{R}$ (Section IV-A, Eq. (53)). -/
noncomputable def ulaDiscreteCoverage {M : ℕ} (N : ℕ) (d lam γ : ℝ)
    (φ : Fin M → ℝ) (m : Fin M) : Finset (Fin M) :=
  @Finset.filter (Fin M) (fun k : Fin M => φ k ∈ ulaCoverageInterval N d lam γ (φ m))
    (Classical.decPred _) Finset.univ

@[simp]
theorem mem_ulaDiscreteCoverage_iff {M : ℕ} (N : ℕ) (d lam γ : ℝ)
    (φ : Fin M → ℝ) (m k : Fin M) :
    k ∈ ulaDiscreteCoverage N d lam γ φ m ↔ φ k ∈ ulaCoverageInterval N d lam γ (φ m) := by
  unfold ulaDiscreteCoverage
  simp

/-- Every grid index $m$ whose angle $\phi_m$ lies in $[-\pi/2, \pi/2]$ is covered by its own
discretized coverage set $\tilde{V}_{\mathbf{w}_m}$. -/
theorem self_mem_ulaDiscreteCoverage {M N : ℕ} (hN : 0 < N) {d lam γ : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hγ : 1 < γ) (φ : Fin M → ℝ) (m : Fin M)
    (hm : φ m ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    m ∈ ulaDiscreteCoverage N d lam γ φ m := by
  rw [mem_ulaDiscreteCoverage_iff]
  exact self_mem_ulaCoverageInterval hN hd hlam hγ hm

/-- **Contiguous Coverage Property for ULA** (Section IV-A, p. 5):
When the sampled angles $\phi_1 \le \phi_2 \le \dots \le \phi_M$ are sorted in non-decreasing
order (`Monotone φ`), each steering vector's discrete coverage set $\tilde{V}_{\mathbf{w}_m}$
forms a contiguous block of indices: if $i \le j \le k$ and $i, k \in \tilde{V}_{\mathbf{w}_m}$,
then $j \in \tilde{V}_{\mathbf{w}_m}$. -/
theorem ulaDiscreteCoverage_contiguous {M : ℕ} (N : ℕ) (d lam γ : ℝ)
    {φ : Fin M → ℝ} (hφ : Monotone φ) (m : Fin M) {i j k : Fin M}
    (hij : i ≤ j) (hjk : j ≤ k)
    (hi : i ∈ ulaDiscreteCoverage N d lam γ φ m)
    (hk : k ∈ ulaDiscreteCoverage N d lam γ φ m) :
    j ∈ ulaDiscreteCoverage N d lam γ φ m := by
  rw [mem_ulaDiscreteCoverage_iff] at hi hk ⊢
  unfold ulaCoverageInterval at hi hk ⊢
  exact ⟨le_trans hi.1 (hφ hij), le_trans (hφ hjk) hk.2⟩

/-- Feasibility predicate for the discretized ULA set cover problem (Eq. (53)):
the selected subset $\zeta_R \subseteq \mathrm{Fin}\, M$ covers every sampled grid index
$k \in \mathrm{Fin}\, M$. -/
def IsDiscreteULACover {M : ℕ} (cov : Fin M → Finset (Fin M)) (ζ_R : Finset (Fin M)) : Prop :=
  ∀ k : Fin M, ∃ m ∈ ζ_R, k ∈ cov m

theorem isDiscreteULACover_iff_biUnion_eq_univ {M : ℕ}
    (cov : Fin M → Finset (Fin M)) (ζ_R : Finset (Fin M)) :
    IsDiscreteULACover cov ζ_R ↔ ζ_R.biUnion cov = Finset.univ := by
  unfold IsDiscreteULACover
  simp [Finset.ext_iff]

/-! ## Section IV-A: Algorithm 1 — Greedy Set Cover with Contiguous Coverage -/

/-- The contiguous prefix $\{\phi_i, \phi_{i+1}, \dots\}$ starting at index $i$ that is covered
by candidate $m$'s coverage set `cov m` (Algorithm 1, Line 9). -/
def contiguousCoveredFrom {M : ℕ} (cov : Fin M → Finset (Fin M)) (m i : Fin M) :
    Finset (Fin M) :=
  Finset.univ.filter fun j : Fin M => i ≤ j ∧ ∀ k : Fin M, i ≤ k → k ≤ j → k ∈ cov m

theorem mem_contiguousCoveredFrom_iff {M : ℕ} (cov : Fin M → Finset (Fin M))
    (m i j : Fin M) :
    j ∈ contiguousCoveredFrom cov m i ↔
      i ≤ j ∧ ∀ k : Fin M, i ≤ k → k ≤ j → k ∈ cov m := by
  simp [contiguousCoveredFrom]

theorem contiguousCoveredFrom_subset_cov {M : ℕ} (cov : Fin M → Finset (Fin M))
    (m i : Fin M) :
    contiguousCoveredFrom cov m i ⊆ cov m := by
  intro j hj
  rw [mem_contiguousCoveredFrom_iff] at hj
  exact hj.2 j hj.1 le_rfl

theorem self_mem_contiguousCoveredFrom {M : ℕ} (cov : Fin M → Finset (Fin M))
    {m i : Fin M} (hi : i ∈ cov m) :
    i ∈ contiguousCoveredFrom cov m i := by
  rw [mem_contiguousCoveredFrom_iff]
  refine ⟨le_rfl, fun k hik hki => ?_⟩
  have hkeq : k = i := le_antisymm hki hik
  rwa [hkeq]

/-- Greedy choice $\hat{m}$ in Algorithm 1 (Line 9): among all candidate steering vectors
$m \in \mathrm{Fin}\, M$ covering the first uncovered element $i$, pick one that maximizes the
cardinality $N_{m, i} = |\mathrm{contiguousCoveredFrom}(\mathrm{cov}, m, i)|$. -/
noncomputable def greedyULAChoice {M : ℕ} (cov : Fin M → Finset (Fin M)) (i : Fin M) : Fin M :=
  let candidates := Finset.univ.filter fun m : Fin M => i ∈ cov m
  if h : candidates.Nonempty then
    Classical.choose
      (candidates.exists_max_image (fun m => (contiguousCoveredFrom cov m i).card) h)
  else i

theorem greedyULAChoice_mem_cov {M : ℕ} (cov : Fin M → Finset (Fin M)) {i : Fin M}
    (hcov : ∃ m : Fin M, i ∈ cov m) :
    i ∈ cov (greedyULAChoice cov i) := by
  rcases hcov with ⟨m₀, hm₀⟩
  have hne : (Finset.univ.filter fun m : Fin M => i ∈ cov m).Nonempty :=
    ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀⟩⟩
  unfold greedyULAChoice
  simp only [hne]
  have hspec :=
    (Classical.choose_spec
      ((Finset.univ.filter fun m : Fin M => i ∈ cov m).exists_max_image
        (fun m => (contiguousCoveredFrom cov m i).card) hne)).1
  exact (Finset.mem_filter.mp hspec).2

/-- Maximality of `greedyULAChoice` (Algorithm 1, Line 9): for every candidate $m$ covering $i$,
$N_{m, i} \le N_{\hat{m}, i}$. -/
theorem card_contiguousCoveredFrom_le_greedyULAChoice {M : ℕ}
    (cov : Fin M → Finset (Fin M)) {i m : Fin M} (hm : i ∈ cov m) :
    (contiguousCoveredFrom cov m i).card ≤
      (contiguousCoveredFrom cov (greedyULAChoice cov i) i).card := by
  have hne : (Finset.univ.filter fun m' : Fin M => i ∈ cov m').Nonempty :=
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
  unfold greedyULAChoice
  simp only [hne]
  exact (Classical.choose_spec
    ((Finset.univ.filter fun m' : Fin M => i ∈ cov m').exists_max_image
      (fun m' => (contiguousCoveredFrom cov m' i).card) hne)).2
    m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)

/-- Recursive loop of **Algorithm 1** (*Greedy Set Cover with Contiguous Coverage*,
`alg:ulaAlg`, Section IV-A): while $\tilde{V}_{\text{uncovered}} \ne \emptyset$, select the
minimum uncovered index $i$, pick the greedy steering vector
$\hat{m} = \mathrm{greedyULAChoice}(i)$, add $\hat{m}$ to $\zeta_R$, and remove its contiguous
covered block from $\tilde{V}_{\text{uncovered}}$. -/
noncomputable def greedyULALoop {M : ℕ} (cov : Fin M → Finset (Fin M))
    (uncovered : Finset (Fin M)) : Finset (Fin M) :=
  if h : uncovered.Nonempty then
    let i := uncovered.min' h
    let mHat := greedyULAChoice cov i
    let removed := insert i (contiguousCoveredFrom cov mHat i)
    have _hcard : (uncovered \ removed).card < uncovered.card :=
      Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub =>
        (Finset.mem_sdiff.mp (hsub (Finset.min'_mem uncovered h))).2
          (Finset.mem_insert_self i _)⟩
    insert mHat (greedyULALoop cov (uncovered \ removed))
  else ∅
termination_by uncovered.card

/-- **Algorithm 1** (`greedyULASetCover`, `alg:ulaAlg`, Section IV-A):
Computes the refined ULA codebook $\zeta_R \subseteq \mathrm{Fin}\, M$ starting from the full
uncovered grid $\tilde{V}_{\text{uncovered}} = \tilde{V}_1 = \mathrm{Finset.univ}$. -/
noncomputable def greedyULASetCover {M : ℕ} (cov : Fin M → Finset (Fin M)) : Finset (Fin M) :=
  greedyULALoop cov Finset.univ

/-- Loop invariant for Algorithm 1: every element of `uncovered` is covered by
`greedyULALoop cov uncovered`. -/
theorem greedyULALoop_covers {M : ℕ} (cov : Fin M → Finset (Fin M))
    (hcov : ∀ k : Fin M, ∃ m : Fin M, k ∈ cov m)
    (uncovered : Finset (Fin M)) :
    ∀ k ∈ uncovered, ∃ m ∈ greedyULALoop cov uncovered, k ∈ cov m := by
  induction uncovered using
      WellFounded.induction (measure (fun s : Finset (Fin M) => s.card)).wf with
  | h s ih =>
    intro k hk
    rw [greedyULALoop]
    have hne : s.Nonempty := ⟨k, hk⟩
    simp only [hne, ↓reduceDIte]
    set i := s.min' hne
    set mHat := greedyULAChoice cov i
    set removed := insert i (contiguousCoveredFrom cov mHat i)
    by_cases hrem : k ∈ removed
    · refine ⟨mHat, Finset.mem_insert_self mHat _, ?_⟩
      rcases Finset.mem_insert.mp hrem with rfl | hcont
      · exact greedyULAChoice_mem_cov cov (hcov i)
      · exact contiguousCoveredFrom_subset_cov cov mHat i hcont
    · have hk_sdiff : k ∈ s \ removed := Finset.mem_sdiff.mpr ⟨hk, hrem⟩
      have hlt : (s \ removed).card < s.card :=
        card_sdiff_lt_of_mem (Finset.min'_mem s hne) (Finset.mem_insert_self i _)
      rcases ih (s \ removed) hlt k hk_sdiff with ⟨m, hm_loop, hkm⟩
      exact ⟨m, Finset.mem_insert_of_mem hm_loop, hkm⟩

/-- Soundness of **Algorithm 1** (`alg:ulaAlg`): whenever the candidate steering vectors cover
the grid $\tilde{V}$, `greedyULASetCover cov` returns a valid set cover $\zeta_R$ of the entire
grid (Eq. (53)). -/
theorem greedyULASetCover_isDiscreteULACover {M : ℕ} (cov : Fin M → Finset (Fin M))
    (hcov : ∀ k : Fin M, ∃ m : Fin M, k ∈ cov m) :
    IsDiscreteULACover cov (greedyULASetCover cov) := by
  intro k
  exact greedyULALoop_covers cov hcov Finset.univ k (Finset.mem_univ k)

/-- Cardinality bound for Algorithm 1: the refined codebook size $|\zeta_R|$ never exceeds the
number of uncovered grid points. -/
theorem card_greedyULALoop_le {M : ℕ} (cov : Fin M → Finset (Fin M))
    (uncovered : Finset (Fin M)) :
    (greedyULALoop cov uncovered).card ≤ uncovered.card := by
  induction uncovered using
      WellFounded.induction (measure (fun s : Finset (Fin M) => s.card)).wf with
  | h s ih =>
    rw [greedyULALoop]
    split_ifs with hne
    · set i := s.min' hne
      set mHat := greedyULAChoice cov i
      set removed := insert i (contiguousCoveredFrom cov mHat i)
      have hlt : (s \ removed).card < s.card :=
        card_sdiff_lt_of_mem (Finset.min'_mem s hne) (Finset.mem_insert_self i _)
      have hih := ih (s \ removed) hlt
      calc
        (insert mHat (greedyULALoop cov (s \ removed))).card
          ≤ (greedyULALoop cov (s \ removed)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (s \ removed).card + 1 := Nat.add_le_add_right hih 1
        _ ≤ s.card := Nat.succ_le_of_lt hlt
    · simp

theorem card_greedyULASetCover_le {M : ℕ} (cov : Fin M → Finset (Fin M)) :
    (greedyULASetCover cov).card ≤ M := by
  unfold greedyULASetCover
  simpa using card_greedyULALoop_le cov Finset.univ

/-- Predicate stating that every candidate set `cov m` is contiguous (order-convex) on `Fin M`. -/
def IsContiguousCoverFamily {M : ℕ} (cov : Fin M → Finset (Fin M)) : Prop :=
  ∀ m : Fin M, ∀ i j k : Fin M, i ≤ j → j ≤ k → i ∈ cov m → k ∈ cov m → j ∈ cov m

/-- Discretized ULA coverage sets form a contiguous cover family whenever the angle grid $\phi$ is
monotone non-decreasing (`ulaDiscreteCoverage_contiguous`). -/
theorem ulaDiscreteCoverage_isContiguousCoverFamily {M : ℕ} (N : ℕ) (d lam γ : ℝ)
    {φ : Fin M → ℝ} (hφ : Monotone φ) :
    IsContiguousCoverFamily (ulaDiscreteCoverage N d lam γ φ) :=
  fun m _ _ _ hij hjk hi hk => ulaDiscreteCoverage_contiguous N d lam γ hφ m hij hjk hi hk

private theorem contiguousCoveredFrom_subset_of_card_le {M : ℕ}
    (cov : Fin M → Finset (Fin M)) (m₁ m₂ i : Fin M)
    (hcard : (contiguousCoveredFrom cov m₁ i).card ≤ (contiguousCoveredFrom cov m₂ i).card) :
    contiguousCoveredFrom cov m₁ i ⊆ contiguousCoveredFrom cov m₂ i := by
  intro j hj₁
  by_contra hj₂
  have hsub : contiguousCoveredFrom cov m₂ i ⊆ contiguousCoveredFrom cov m₁ i := by
    intro b hb₂
    have hb₂_spec := (mem_contiguousCoveredFrom_iff cov m₂ i b).mp hb₂
    have hlt : b < j := by
      by_contra hnot
      have hjb : j ≤ b := le_of_not_gt hnot
      have hj₁_spec := (mem_contiguousCoveredFrom_iff cov m₁ i j).mp hj₁
      exact hj₂ ((mem_contiguousCoveredFrom_iff cov m₂ i j).mpr
        ⟨hj₁_spec.1, fun k hik hkj => hb₂_spec.2 k hik (le_trans hkj hjb)⟩)
    have hj₁_spec := (mem_contiguousCoveredFrom_iff cov m₁ i j).mp hj₁
    exact (mem_contiguousCoveredFrom_iff cov m₁ i b).mpr
      ⟨hb₂_spec.1, fun k hik hkb => hj₁_spec.2 k hik (le_trans hkb (le_of_lt hlt))⟩
  have hssub : contiguousCoveredFrom cov m₂ i ⊂ contiguousCoveredFrom cov m₁ i :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hj₂ (heq ▸ hj₁)⟩
  exact not_lt_of_ge hcard (Finset.card_lt_card hssub)

private theorem greedyULALoop_card_le_of_upper {M : ℕ} (cov : Fin M → Finset (Fin M))
    (hcontig : IsContiguousCoverFamily cov) (uncovered : Finset (Fin M))
    (hupper : ∀ x ∈ uncovered, ∀ y : Fin M, x ≤ y → y ∈ uncovered)
    (S : Finset (Fin M)) (hS : ∀ k ∈ uncovered, ∃ m ∈ S, k ∈ cov m) :
    (greedyULALoop cov uncovered).card ≤ S.card := by
  induction uncovered using
      WellFounded.induction (measure (fun s : Finset (Fin M) => s.card)).wf generalizing S with
  | h s ih =>
    rw [greedyULALoop]
    split_ifs with hne
    · set i := s.min' hne
      set mHat := greedyULAChoice cov i
      set removed := insert i (contiguousCoveredFrom cov mHat i)
      have hi_mem : i ∈ s := Finset.min'_mem s hne
      rcases hS i hi_mem with ⟨m, hmS, him⟩
      have hcov_sub : ∀ j ∈ s, j ∈ cov m → j ∈ removed := by
        intro j hjs hjm
        have hij : i ≤ j := Finset.min'_le s j hjs
        have hj_m : j ∈ contiguousCoveredFrom cov m i :=
          (mem_contiguousCoveredFrom_iff cov m i j).mpr
            ⟨hij, fun k hik hkj => hcontig m i k j hik hkj him hjm⟩
        have hcard := card_contiguousCoveredFrom_le_greedyULAChoice cov him
        have hj_mHat := contiguousCoveredFrom_subset_of_card_le cov m mHat i hcard hj_m
        exact Finset.mem_insert_of_mem hj_mHat
      have hupper' : ∀ x ∈ s \ removed, ∀ y : Fin M, x ≤ y → y ∈ s \ removed := by
        intro x hx y hxy
        rcases Finset.mem_sdiff.mp hx with ⟨hxs, hxnot⟩
        refine Finset.mem_sdiff.mpr ⟨hupper x hxs y hxy, ?_⟩
        intro hyrem
        have hix : i ≤ x := Finset.min'_le s x hxs
        rcases Finset.mem_insert.mp hyrem with rfl | hycont
        · have hxi : x = i := le_antisymm hxy hix
          exact hxnot (hxi ▸ Finset.mem_insert_self i _)
        · have hy_spec := (mem_contiguousCoveredFrom_iff cov mHat i y).mp hycont
          have hxcont : x ∈ contiguousCoveredFrom cov mHat i :=
            (mem_contiguousCoveredFrom_iff cov mHat i x).mpr
              ⟨hix, fun k hik hkx => hy_spec.2 k hik (le_trans hkx hxy)⟩
          exact hxnot (Finset.mem_insert_of_mem hxcont)
      have hS' : ∀ k ∈ s \ removed, ∃ m' ∈ S.erase m, k ∈ cov m' := by
        intro k hk
        rcases Finset.mem_sdiff.mp hk with ⟨hks, hknot⟩
        rcases hS k hks with ⟨m', hm'S, hkm'⟩
        have hm'ne : m' ≠ m := by
          rintro rfl
          exact hknot (hcov_sub k hks hkm')
        exact ⟨m', Finset.mem_erase.mpr ⟨hm'ne, hm'S⟩, hkm'⟩
      have hlt : (s \ removed).card < s.card :=
        card_sdiff_lt_of_mem hi_mem (Finset.mem_insert_self i _)
      have hih := ih (s \ removed) hlt hupper' (S.erase m) hS'
      calc
        (insert mHat (greedyULALoop cov (s \ removed))).card
          ≤ (greedyULALoop cov (s \ removed)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (S.erase m).card + 1 := Nat.add_le_add_right hih 1
        _ = S.card := Finset.card_erase_add_one hmS
    · simp

/-- **Exact Global Optimality of Algorithm 1** (`alg:ulaAlg`, Section IV-A):
for any contiguous cover family `cov` on `Fin M` and any valid discrete cover `S`, the refined
codebook returned by `greedyULASetCover cov` has minimum possible cardinality
`|(greedyULASetCover cov)| ≤ |S|`. -/
theorem greedyULASetCover_card_le_of_isDiscreteULACover {M : ℕ}
    (cov : Fin M → Finset (Fin M)) (hcontig : IsContiguousCoverFamily cov)
    {S : Finset (Fin M)} (hS : IsDiscreteULACover cov S) :
    (greedyULASetCover cov).card ≤ S.card := by
  unfold greedyULASetCover
  exact greedyULALoop_card_le_of_upper cov hcontig Finset.univ
    (fun _ _ _ _ => Finset.mem_univ _) S (fun k _ => hS k)

/-- Global optimality of Algorithm 1 specialized to the discretized ULA codebook refinement problem
(Eq. (53)) on any monotone angle grid $\phi_1 \le \dots \le \phi_M$. -/
theorem ula_greedyULASetCover_optimal {M : ℕ} (N : ℕ) (d lam γ : ℝ)
    {φ : Fin M → ℝ} (hφ : Monotone φ) {S : Finset (Fin M)}
    (hS : IsDiscreteULACover (ulaDiscreteCoverage N d lam γ φ) S) :
    (greedyULASetCover (ulaDiscreteCoverage N d lam γ φ)).card ≤ S.card :=
  greedyULASetCover_card_le_of_isDiscreteULACover _
    (ulaDiscreteCoverage_isContiguousCoverFamily N d lam γ hφ) hS

/-- **End-to-End ULA Codebook Refinement Guarantee** (Sections III-A and IV-A):
For any sampled grid $\phi : \mathrm{Fin}\, M \to \mathbb{R}$ in the full visibility range
$[-\pi/2, \pi/2]$ (including end-fire endpoints $\pm \pi/2$), the refined codebook
$\zeta_R = \mathrm{greedyULASetCover}(\mathrm{ulaDiscreteCoverage}\, N\, d\, \lambda\,
\gamma_{\mathrm{f}}\, \phi)$
returned by Algorithm 1 guarantees that for every grid angle $\phi_k$, there exists a selected
steering vector $m \in \zeta_R$ whose ULA array gain ratio at $\phi_k$ satisfies
$D_{\phi_m}(\phi_k - \phi_m) \ge 1/\gamma_{\mathrm{f}}$. -/
theorem ula_refined_codebook_gain_guarantee {M N : ℕ} (hN : 0 < N)
    {d lam γ_f : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hγ : 1 < γ_f)
    (φ : Fin M → ℝ)
    (hvis : ∀ k : Fin M, φ k ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    let cov := ulaDiscreteCoverage N d lam γ_f φ
    let ζ_R := greedyULASetCover cov
    ∀ k : Fin M, ∃ m ∈ ζ_R,
      1 / γ_f ≤ ulaDeviationGainRatio N d lam (φ m) (φ k - φ m) := by
  intro cov ζ_R k
  have hcov : ∀ j : Fin M, ∃ m : Fin M, j ∈ cov m := fun j =>
    ⟨j, self_mem_ulaDiscreteCoverage hN hd hlam hγ φ j (hvis j)⟩
  rcases greedyULASetCover_isDiscreteULACover cov hcov k with ⟨m, hm_mem, hk_cov⟩
  refine ⟨m, hm_mem, ?_⟩
  have hmem_int : φ k ∈ ulaCoverageInterval N d lam γ_f (φ m) :=
    (mem_ulaDiscreteCoverage_iff N d lam γ_f φ m k).mp hk_cov
  have hΔ : φ k - φ m ∈ Set.Icc (ulaLowerDelta N d lam γ_f (φ m))
      (ulaUpperDelta N d lam γ_f (φ m)) :=
    (mem_ulaCoverageInterval_iff N d lam γ_f (φ m) (φ k)).mp hmem_int
  have hadd : φ m + (φ k - φ m) = φ k := by ring
  have hvis_k : φ m + (φ k - φ m) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [hadd]
    exact hvis k
  exact ulaDeviationGainRatio_ge_of_mem_coverageInterval hN hd hlam hγ hvis_k hΔ

/-! ## Section IV-B: URA 2D Continuous and Discrete Set Cover Formulations (Eqs. (54)–(55)) -/

/-- The 2D rectangular coverage region
$V_{\mathbf{w}_{\theta_x, \theta_y}} =
  [\theta_x + \mathrm{L}\Delta_{\theta_x}, \theta_x + \mathrm{U}\Delta_{\theta_x}] \times
  [\theta_y + \mathrm{L}\Delta_{\theta_y}, \theta_y + \mathrm{U}\Delta_{\theta_y}]$
of a URA steering vector centered at $(\theta_x, \theta_y)$ (Section IV-B, Eq. (54)). -/
noncomputable def uraCoverageBox (N₁ N₂ : ℕ) (d₁ d₂ lam γ_f θ_x θ_y : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (θ_x + uraLowerDelta N₁ d₁ lam γ_f θ_x) (θ_x + uraUpperDelta N₁ d₁ lam γ_f θ_x) ×ˢ
    Set.Icc (θ_y + uraLowerDelta N₂ d₂ lam γ_f θ_y) (θ_y + uraUpperDelta N₂ d₂ lam γ_f θ_y)

theorem mem_uraCoverageBox_iff (N₁ N₂ : ℕ) (d₁ d₂ lam γ_f θ_x θ_y ϑ_x ϑ_y : ℝ) :
    (ϑ_x, ϑ_y) ∈ uraCoverageBox N₁ N₂ d₁ d₂ lam γ_f θ_x θ_y ↔
      ϑ_x - θ_x ∈
        Set.Icc (uraLowerDelta N₁ d₁ lam γ_f θ_x) (uraUpperDelta N₁ d₁ lam γ_f θ_x) ∧
      ϑ_y - θ_y ∈
        Set.Icc (uraLowerDelta N₂ d₂ lam γ_f θ_y) (uraUpperDelta N₂ d₂ lam γ_f θ_y) := by
  unfold uraCoverageBox
  simp only [Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨⟨hlx, hux⟩, ⟨hly, huy⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hlx, hux⟩, ⟨hly, huy⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every steering pair $(\theta_x, \theta_y) \in [-\pi/2, \pi/2]^2$ lies inside its own 2D URA
coverage rectangle $V_{\mathbf{w}_{\theta_x, \theta_y}}$. -/
theorem self_mem_uraCoverageBox {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {d₁ d₂ lam γ_f θ_x θ_y : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hlam : 0 < lam) (hγ : 1 < γ_f)
    (hx : θ_x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hy : θ_y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    (θ_x, θ_y) ∈ uraCoverageBox N₁ N₂ d₁ d₂ lam γ_f θ_x θ_y := by
  rw [mem_uraCoverageBox_iff, sub_self, sub_self]
  have hrad₁ : 0 < uraSinRadius N₁ d₁ lam γ_f := uraSinRadius_pos hN₁ hd₁ hlam hγ
  have hrad₂ : 0 < uraSinRadius N₂ d₂ lam γ_f := uraSinRadius_pos hN₂ hd₂ hlam hγ
  have hsin_x : Real.arcsin (Real.sin θ_x) = θ_x := Real.arcsin_sin hx.1 hx.2
  have hsin_y : Real.arcsin (Real.sin θ_y) = θ_y := Real.arcsin_sin hy.1 hy.2
  rw [uraLowerDelta_def, uraUpperDelta_def, uraLowerDelta_def, uraUpperDelta_def]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := Real.arcsin_le_arcsin
      (by linarith : -uraSinRadius N₁ d₁ lam γ_f + Real.sin θ_x ≤ Real.sin θ_x)
    linarith
  · have := Real.arcsin_le_arcsin
      (by linarith : Real.sin θ_x ≤ uraSinRadius N₁ d₁ lam γ_f + Real.sin θ_x)
    linarith
  · have := Real.arcsin_le_arcsin
      (by linarith : -uraSinRadius N₂ d₂ lam γ_f + Real.sin θ_y ≤ Real.sin θ_y)
    linarith
  · have := Real.arcsin_le_arcsin
      (by linarith : Real.sin θ_y ≤ uraSinRadius N₂ d₂ lam γ_f + Real.sin θ_y)
    linarith

/-- Feasibility predicate for the continuous 2D URA codebook refinement problem (Eq. (54)). -/
def IsContinuousURACover {M K : ℕ} (N₁ N₂ : ℕ) (d₁ d₂ lam γ_f : ℝ)
    (φ₁ : Fin M → ℝ) (φ₂ : Fin K → ℝ) (V : Set (ℝ × ℝ))
    (S : Finset (Fin M × Fin K)) : Prop :=
  V ⊆ ⋃ lm ∈ S, uraCoverageBox N₁ N₂ d₁ d₂ lam γ_f (φ₁ lm.1) (φ₂ lm.2)

/-- The discretized 2D coverage subset
$\tilde{V}_{\mathbf{w}_{l,m}} \subseteq \mathrm{Fin}\, M \times \mathrm{Fin}\, K$
of candidate steering vector $\mathbf{w}_{l, m}$ on the 2D grid $\tilde{V}_1 \times \tilde{V}_2$
(Section IV-B, Eq. (55)). -/
noncomputable def uraDiscreteCoverage {M K : ℕ} (N₁ N₂ : ℕ) (d₁ d₂ lam γ_f : ℝ)
    (φ₁ : Fin M → ℝ) (φ₂ : Fin K → ℝ) (lm : Fin M × Fin K) :
    Finset (Fin M × Fin K) :=
  @Finset.filter (Fin M × Fin K)
    (fun ij : Fin M × Fin K =>
      (φ₁ ij.1, φ₂ ij.2) ∈ uraCoverageBox N₁ N₂ d₁ d₂ lam γ_f (φ₁ lm.1) (φ₂ lm.2))
    (Classical.decPred _) Finset.univ

@[simp]
theorem mem_uraDiscreteCoverage_iff {M K : ℕ} (N₁ N₂ : ℕ) (d₁ d₂ lam γ_f : ℝ)
    (φ₁ : Fin M → ℝ) (φ₂ : Fin K → ℝ) (lm ij : Fin M × Fin K) :
    ij ∈ uraDiscreteCoverage N₁ N₂ d₁ d₂ lam γ_f φ₁ φ₂ lm ↔
      (φ₁ ij.1, φ₂ ij.2) ∈ uraCoverageBox N₁ N₂ d₁ d₂ lam γ_f (φ₁ lm.1) (φ₂ lm.2) := by
  unfold uraDiscreteCoverage
  simp

theorem self_mem_uraDiscreteCoverage {M K N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {d₁ d₂ lam γ_f : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hlam : 0 < lam) (hγ : 1 < γ_f)
    (φ₁ : Fin M → ℝ) (φ₂ : Fin K → ℝ) (lm : Fin M × Fin K)
    (h1 : φ₁ lm.1 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (h2 : φ₂ lm.2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    lm ∈ uraDiscreteCoverage N₁ N₂ d₁ d₂ lam γ_f φ₁ φ₂ lm := by
  rw [mem_uraDiscreteCoverage_iff]
  exact self_mem_uraCoverageBox hN₁ hN₂ hd₁ hd₂ hlam hγ h1 h2

/-- **2D Contiguous Rectangular Coverage Property for URA** (Section IV-B, p. 5):
When $\phi_1 : \mathrm{Fin}\, M \to \mathbb{R}$ and $\phi_2 : \mathrm{Fin}\, K \to \mathbb{R}$
are sorted in non-decreasing order, each URA steering vector's discrete coverage set
$\tilde{V}_{\mathbf{w}_{l,m}}$ is closed under componentwise betweenness on the 2D grid. -/
theorem uraDiscreteCoverage_contiguous {M K : ℕ} (N₁ N₂ : ℕ) (d₁ d₂ lam γ_f : ℝ)
    {φ₁ : Fin M → ℝ} {φ₂ : Fin K → ℝ} (hφ₁ : Monotone φ₁) (hφ₂ : Monotone φ₂)
    (lm : Fin M × Fin K) {a b c : Fin M × Fin K}
    (hab₁ : a.1 ≤ b.1) (hbc₁ : b.1 ≤ c.1)
    (hab₂ : a.2 ≤ b.2) (hbc₂ : b.2 ≤ c.2)
    (ha : a ∈ uraDiscreteCoverage N₁ N₂ d₁ d₂ lam γ_f φ₁ φ₂ lm)
    (hc : c ∈ uraDiscreteCoverage N₁ N₂ d₁ d₂ lam γ_f φ₁ φ₂ lm) :
    b ∈ uraDiscreteCoverage N₁ N₂ d₁ d₂ lam γ_f φ₁ φ₂ lm := by
  rw [mem_uraDiscreteCoverage_iff] at ha hc ⊢
  unfold uraCoverageBox at ha hc ⊢
  simp only [Set.mem_prod, Set.mem_Icc] at ha hc ⊢
  exact ⟨⟨le_trans ha.1.1 (hφ₁ hab₁), le_trans (hφ₁ hbc₁) hc.1.2⟩,
    ⟨le_trans ha.2.1 (hφ₂ hab₂), le_trans (hφ₂ hbc₂) hc.2.2⟩⟩

/-- Feasibility predicate for the discretized 2D URA set cover problem (Eq. (55)). -/
def IsDiscreteURACover {M K : ℕ}
    (cov : Fin M × Fin K → Finset (Fin M × Fin K))
    (ζ_R : Finset (Fin M × Fin K)) : Prop :=
  ∀ ij : Fin M × Fin K, ∃ lm ∈ ζ_R, ij ∈ cov lm

/-! ## Section IV-B: Algorithm 2 — Greedy Set Cover with Contiguous 2D Coverage -/

/-- Lexicographic minimum uncovered pair $(i, j) \in \tilde{V}_{\text{uncovered}}$
(Algorithm 2, Lines 8–9): first minimize the azimuth index
$i = \min \{i : \exists k, (\phi_{1,i}, \phi_{2,k}) \in \tilde{V}_{\text{uncovered}}\}$,
then minimize the elevation index
$j = \min \{j : (\phi_{1,i}, \phi_{2,j}) \in \tilde{V}_{\text{uncovered}}\}$. -/
def minUncoveredURA {M K : ℕ} (uncovered : Finset (Fin M × Fin K))
    (h : uncovered.Nonempty) : Fin M × Fin K :=
  let i := (uncovered.image Prod.fst).min' (h.image Prod.fst)
  have hrow : (uncovered.filter fun p => p.1 = i).Nonempty := by
    have hi : i ∈ uncovered.image Prod.fst :=
      Finset.min'_mem (uncovered.image Prod.fst) (h.image Prod.fst)
    rcases Finset.mem_image.mp hi with ⟨p, hp, hp1⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hp1⟩⟩
  let j := ((uncovered.filter fun p => p.1 = i).image Prod.snd).min' (hrow.image Prod.snd)
  (i, j)

/-- The pair $(i, j) = \mathrm{minUncoveredURA}(\mathrm{uncovered}, h)$ always belongs to
`uncovered` and satisfies the two-stage minimality of Algorithm 2, Lines 8–9. -/
theorem minUncoveredURA_mem {M K : ℕ} (uncovered : Finset (Fin M × Fin K))
    (h : uncovered.Nonempty) :
    minUncoveredURA uncovered h ∈ uncovered := by
  unfold minUncoveredURA
  set i := (uncovered.image Prod.fst).min' (h.image Prod.fst)
  have hrow : (uncovered.filter fun p => p.1 = i).Nonempty := by
    have hi : i ∈ uncovered.image Prod.fst :=
      Finset.min'_mem (uncovered.image Prod.fst) (h.image Prod.fst)
    rcases Finset.mem_image.mp hi with ⟨p, hp, hp1⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hp1⟩⟩
  set j := ((uncovered.filter fun p => p.1 = i).image Prod.snd).min' (hrow.image Prod.snd)
  have hj : j ∈ (uncovered.filter fun p => p.1 = i).image Prod.snd :=
    Finset.min'_mem _ (hrow.image Prod.snd)
  rcases Finset.mem_image.mp hj with ⟨⟨i', j'⟩, hmem, hjeq⟩
  rcases Finset.mem_filter.mp hmem with ⟨hunc, hieq⟩
  dsimp at hjeq hieq
  change (i, j) ∈ uncovered
  rwa [← hieq, ← hjeq]

theorem minUncoveredURA_le_fst {M K : ℕ} (uncovered : Finset (Fin M × Fin K))
    (h : uncovered.Nonempty) {p : Fin M × Fin K} (hp : p ∈ uncovered) :
    (minUncoveredURA uncovered h).1 ≤ p.1 := by
  unfold minUncoveredURA
  exact Finset.min'_le _ p.1 (Finset.mem_image_of_mem Prod.fst hp)

/-- Second-stage minimality of `minUncoveredURA` (Algorithm 2, Line 9): among all uncovered pairs
sharing the minimum first coordinate $i$, the selected pair minimizes the second coordinate $j$. -/
theorem minUncoveredURA_le_snd {M K : ℕ} (uncovered : Finset (Fin M × Fin K))
    (h : uncovered.Nonempty) {p : Fin M × Fin K} (hp : p ∈ uncovered)
    (hp1 : p.1 = (minUncoveredURA uncovered h).1) :
    (minUncoveredURA uncovered h).2 ≤ p.2 := by
  unfold minUncoveredURA at hp1 ⊢
  exact Finset.min'_le _ p.2 (Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mpr ⟨hp, hp1⟩))

/-- Greedy choice $(l, m)$ in Algorithm 2 (Line 10): among all candidate steering vectors
$\mathbf{w}_{l, m}$ covering $(i, j)$, select one that minimizes the remaining uncovered
cardinality $|\tilde{V}_{\text{uncovered}} \setminus \tilde{V}_{\mathbf{w}_{l,m}}|$. -/
noncomputable def greedyURAChoice {M K : ℕ}
    (cov : Fin M × Fin K → Finset (Fin M × Fin K))
    (uncovered : Finset (Fin M × Fin K)) (ij : Fin M × Fin K) : Fin M × Fin K :=
  let candidates := Finset.univ.filter fun lm : Fin M × Fin K => ij ∈ cov lm
  if h : candidates.Nonempty then
    Classical.choose
      (candidates.exists_min_image (fun lm => (uncovered \ cov lm).card) h)
  else ij

theorem greedyURAChoice_mem_cov {M K : ℕ}
    (cov : Fin M × Fin K → Finset (Fin M × Fin K))
    (uncovered : Finset (Fin M × Fin K)) {ij : Fin M × Fin K}
    (hcov : ∃ lm : Fin M × Fin K, ij ∈ cov lm) :
    ij ∈ cov (greedyURAChoice cov uncovered ij) := by
  rcases hcov with ⟨lm₀, hlm₀⟩
  have hne : (Finset.univ.filter fun lm : Fin M × Fin K => ij ∈ cov lm).Nonempty :=
    ⟨lm₀, Finset.mem_filter.mpr ⟨Finset.mem_univ lm₀, hlm₀⟩⟩
  unfold greedyURAChoice
  simp only [hne]
  have hspec :=
    (Classical.choose_spec
      ((Finset.univ.filter fun lm : Fin M × Fin K => ij ∈ cov lm).exists_min_image
        (fun lm => (uncovered \ cov lm).card) hne)).1
  exact (Finset.mem_filter.mp hspec).2

/-- Optimality of `greedyURAChoice` at each step of Algorithm 2 (Line 10): for any candidate
$(l', m')$ covering $(i, j)$, the selected codeword $(l, m)$ leaves no more uncovered grid pairs
than $(l', m')$. -/
theorem card_sdiff_greedyURAChoice_le {M K : ℕ}
    (cov : Fin M × Fin K → Finset (Fin M × Fin K))
    (uncovered : Finset (Fin M × Fin K)) {ij lm : Fin M × Fin K}
    (hlm : ij ∈ cov lm) :
    (uncovered \ cov (greedyURAChoice cov uncovered ij)).card ≤
      (uncovered \ cov lm).card := by
  have hne : (Finset.univ.filter fun lm' : Fin M × Fin K => ij ∈ cov lm').Nonempty :=
    ⟨lm, Finset.mem_filter.mpr ⟨Finset.mem_univ lm, hlm⟩⟩
  unfold greedyURAChoice
  simp only [hne]
  exact (Classical.choose_spec
    ((Finset.univ.filter fun lm' : Fin M × Fin K => ij ∈ cov lm').exists_min_image
      (fun lm' => (uncovered \ cov lm').card) hne)).2
    lm (Finset.mem_filter.mpr ⟨Finset.mem_univ lm, hlm⟩)

/-- Recursive loop of **Algorithm 2** (*Greedy Set Cover with Contiguous Two-Dimensional Coverage*,
`alg:uraAlg`, Section IV-B). -/
noncomputable def greedyURALoop {M K : ℕ}
    (cov : Fin M × Fin K → Finset (Fin M × Fin K))
    (uncovered : Finset (Fin M × Fin K)) : Finset (Fin M × Fin K) :=
  if h : uncovered.Nonempty then
    let ij := minUncoveredURA uncovered h
    let lm := greedyURAChoice cov uncovered ij
    let removed := insert ij (cov lm)
    have _hcard : (uncovered \ removed).card < uncovered.card :=
      Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub =>
        (Finset.mem_sdiff.mp (hsub (minUncoveredURA_mem uncovered h))).2
          (Finset.mem_insert_self ij _)⟩
    insert lm (greedyURALoop cov (uncovered \ removed))
  else ∅
termination_by uncovered.card

/-- **Algorithm 2** (`greedyURASetCover`, `alg:uraAlg`, Section IV-B):
Computes the refined 2D URA codebook $\zeta_R \subseteq \mathrm{Fin}\, M \times \mathrm{Fin}\, K$
starting from $\tilde{V}_{\text{uncovered}} = \tilde{V}_1 \times \tilde{V}_2 =
\mathrm{Finset.univ}$. -/
noncomputable def greedyURASetCover {M K : ℕ}
    (cov : Fin M × Fin K → Finset (Fin M × Fin K)) : Finset (Fin M × Fin K) :=
  greedyURALoop cov Finset.univ

theorem greedyURALoop_covers {M K : ℕ}
    (cov : Fin M × Fin K → Finset (Fin M × Fin K))
    (hcov : ∀ pq : Fin M × Fin K, ∃ lm : Fin M × Fin K, pq ∈ cov lm)
    (uncovered : Finset (Fin M × Fin K)) :
    ∀ pq ∈ uncovered, ∃ lm ∈ greedyURALoop cov uncovered, pq ∈ cov lm := by
  induction uncovered using
      WellFounded.induction (measure (fun s : Finset (Fin M × Fin K) => s.card)).wf with
  | h s ih =>
    intro pq hpq
    rw [greedyURALoop]
    have hne : s.Nonempty := ⟨pq, hpq⟩
    simp only [hne, ↓reduceDIte]
    set ij := minUncoveredURA s hne
    set lm := greedyURAChoice cov s ij
    set removed := insert ij (cov lm)
    by_cases hrem : pq ∈ removed
    · refine ⟨lm, Finset.mem_insert_self lm _, ?_⟩
      rcases Finset.mem_insert.mp hrem with rfl | hmem_cov
      · exact greedyURAChoice_mem_cov cov s (hcov ij)
      · exact hmem_cov
    · have hpq_sdiff : pq ∈ s \ removed := Finset.mem_sdiff.mpr ⟨hpq, hrem⟩
      have hlt : (s \ removed).card < s.card :=
        card_sdiff_lt_of_mem (minUncoveredURA_mem s hne) (Finset.mem_insert_self ij _)
      rcases ih (s \ removed) hlt pq hpq_sdiff with ⟨lm', hlm'_loop, hpq_cov⟩
      exact ⟨lm', Finset.mem_insert_of_mem hlm'_loop, hpq_cov⟩

/-- Soundness of **Algorithm 2** (`alg:uraAlg`): whenever the candidate steering vectors cover
the 2D grid $\tilde{V}_1 \times \tilde{V}_2$, `greedyURASetCover cov` returns a valid 2D set
cover $\zeta_R$ (Eq. (55)). -/
theorem greedyURASetCover_isDiscreteURACover {M K : ℕ}
    (cov : Fin M × Fin K → Finset (Fin M × Fin K))
    (hcov : ∀ pq : Fin M × Fin K, ∃ lm : Fin M × Fin K, pq ∈ cov lm) :
    IsDiscreteURACover cov (greedyURASetCover cov) := by
  intro pq
  exact greedyURALoop_covers cov hcov Finset.univ pq (Finset.mem_univ pq)

/-- Cardinality bound for Algorithm 2: $|\zeta_R| \le M \cdot K$. -/
theorem card_greedyURALoop_le {M K : ℕ}
    (cov : Fin M × Fin K → Finset (Fin M × Fin K))
    (uncovered : Finset (Fin M × Fin K)) :
    (greedyURALoop cov uncovered).card ≤ uncovered.card := by
  induction uncovered using
      WellFounded.induction (measure (fun s : Finset (Fin M × Fin K) => s.card)).wf with
  | h s ih =>
    rw [greedyURALoop]
    split_ifs with hne
    · set ij := minUncoveredURA s hne
      set lm := greedyURAChoice cov s ij
      set removed := insert ij (cov lm)
      have hlt : (s \ removed).card < s.card :=
        card_sdiff_lt_of_mem (minUncoveredURA_mem s hne) (Finset.mem_insert_self ij _)
      have hih := ih (s \ removed) hlt
      calc
        (insert lm (greedyURALoop cov (s \ removed))).card
          ≤ (greedyURALoop cov (s \ removed)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (s \ removed).card + 1 := Nat.add_le_add_right hih 1
        _ ≤ s.card := Nat.succ_le_of_lt hlt
    · simp

theorem card_greedyURASetCover_le {M K : ℕ}
    (cov : Fin M × Fin K → Finset (Fin M × Fin K)) :
    (greedyURASetCover cov).card ≤ M * K := by
  unfold greedyURASetCover
  simpa using card_greedyURALoop_le cov Finset.univ

/-- **End-to-End 2D URA Codebook Refinement Guarantee** (Sections III-B and IV-B):
For any 2D angular grid $\phi_1 : \mathrm{Fin}\, M \to \mathbb{R}$,
$\phi_2 : \mathrm{Fin}\, K \to \mathbb{R}$ inside the full visibility range $[-\pi/2, \pi/2]$
(including end-fire endpoints $\pm \pi/2$), the refined codebook
$\zeta_R = \mathrm{greedyURASetCover}(\mathrm{uraDiscreteCoverage}\, N_1\, N_2\, d_1\, d_2\,
\lambda\, \gamma_{\mathrm{f}}\, \phi_1\, \phi_2)$
returned by Algorithm 2 guarantees that for every 2D grid direction $(\phi_{1,i}, \phi_{2,j})$,
there exists $(l, m) \in \zeta_R$ whose URA array gain ratio satisfies
$\bar{D}_{\phi_{1,l}, \phi_{2,m}}(\phi_{1,i} - \phi_{1,l}, \phi_{2,j} - \phi_{2,m}) \ge
1/\gamma_{\mathrm{f}}$. -/
theorem ura_refined_codebook_gain_guarantee {M K N₁ N₂ : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {d₁ d₂ lam γ_f : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hlam : 0 < lam) (hγ : 1 < γ_f)
    (φ₁ : Fin M → ℝ) (φ₂ : Fin K → ℝ)
    (hvis₁ : ∀ i : Fin M, φ₁ i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hvis₂ : ∀ j : Fin K, φ₂ j ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    let cov := uraDiscreteCoverage N₁ N₂ d₁ d₂ lam γ_f φ₁ φ₂
    let ζ_R := greedyURASetCover cov
    ∀ ij : Fin M × Fin K, ∃ lm ∈ ζ_R,
      1 / γ_f ≤
        uraDeviationGainRatio N₁ N₂ d₁ d₂ lam (φ₁ lm.1) (φ₂ lm.2)
          (φ₁ ij.1 - φ₁ lm.1) (φ₂ ij.2 - φ₂ lm.2) := by
  intro cov ζ_R ij
  have hcov : ∀ pq : Fin M × Fin K, ∃ lm : Fin M × Fin K, pq ∈ cov lm := fun pq =>
    ⟨pq, self_mem_uraDiscreteCoverage hN₁ hN₂ hd₁ hd₂ hlam hγ φ₁ φ₂ pq (hvis₁ pq.1) (hvis₂ pq.2)⟩
  rcases greedyURASetCover_isDiscreteURACover cov hcov ij with ⟨lm, hlm_mem, hij_cov⟩
  refine ⟨lm, hlm_mem, ?_⟩
  have hbox : (φ₁ ij.1, φ₂ ij.2) ∈ uraCoverageBox N₁ N₂ d₁ d₂ lam γ_f (φ₁ lm.1) (φ₂ lm.2) :=
    (mem_uraDiscreteCoverage_iff N₁ N₂ d₁ d₂ lam γ_f φ₁ φ₂ lm ij).mp hij_cov
  rcases (mem_uraCoverageBox_iff N₁ N₂ d₁ d₂ lam γ_f
    (φ₁ lm.1) (φ₂ lm.2) (φ₁ ij.1) (φ₂ ij.2)).mp hbox with ⟨hΔx, hΔy⟩
  have hadd₁ : φ₁ lm.1 + (φ₁ ij.1 - φ₁ lm.1) = φ₁ ij.1 := by ring
  have hadd₂ : φ₂ lm.2 + (φ₂ ij.2 - φ₂ lm.2) = φ₂ ij.2 := by ring
  have hvis_x : φ₁ lm.1 + (φ₁ ij.1 - φ₁ lm.1) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [hadd₁]; exact hvis₁ ij.1
  have hvis_y : φ₂ lm.2 + (φ₂ ij.2 - φ₂ lm.2) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [hadd₂]; exact hvis₂ ij.2
  exact uraDeviationGainRatio_ge_of_mem_coverageBox hN₁ hN₂ hd₁ hd₂ hlam hγ
    hvis_x hvis_y hΔx hΔy

/-! ## Section V: Concrete Experimental Setup Non-Vacuity Verification -/

/-- Joint intended-domain non-vacuity theorem for the experimental mmWave setup in Section V
(4-antenna ULA and $4 \times 4$ Sivers EVK02004 URA with 10-bit phase shifters, element spacing
$d = 5.15\text{ mm}$, carrier frequency $f = 25.1\text{ GHz}$, and $\gamma = 3$ dB loss threshold):
1. The initial codebook sizes are $1024^4$ (4-antenna ULA) and $1024^{16}$ (16-antenna URA).
2. The element spacing satisfies the grating-lobe-free condition of Remark 2
   (`GratingLobeSpacingBound`) over the entire $[-\pi/2, \pi/2]$ visibility range.
3. The linear degradation threshold $\gamma_{\mathrm{f}} = 10^{3/10}$ satisfies
   $1 < \gamma_{\mathrm{f}} \le 2\pi$, so Remark 1 applies (`ulaAuxFunc` has **exactly three real
   roots** $\{-\alpha^*, 0, \alpha^*\}$).
4. Both Lemma 1 (for ULA) and Lemma 2 (for URA) hold with non-empty, positive-width phase coverage
   intervals on which the array gain ratios are at least $1 / 10^{3/10}$.
5. Algorithms 1 and 2 produce refined codebooks on a concrete full-visibility grid spanning
   $[-\pi/2, \pi/2]$ (including end-fire endpoints $\pm \pi/2$) with guaranteed
   $1 / \gamma_{\mathrm{f}}$ array gain ratio and global optimality of Algorithm 1. -/
theorem experimental_mmwave_setup_nonvacuous :
    let γ_f := degradationFactor 3
    let d : ℝ := 5.15 / 1000
    let lam : ℝ := 299792458 / (25.1 * 10 ^ 9)
    let φ : Fin 5 → ℝ := fun k => -(Real.pi / 2) + (k : ℝ) * (Real.pi / 4)
    Fintype.card (InitialCodebookIndex 4 10) = 1024 ^ 4 ∧
      Fintype.card (InitialCodebookIndex 16 10) = 1024 ^ 16 ∧
      GratingLobeSpacingBound d lam (Real.pi / 2) ∧
      1 < γ_f ∧
      γ_f ≤ 2 * Real.pi ∧
      0 < ulaAlphaStar γ_f ∧
      0 < uraAlphaStar γ_f ∧
      ({α : ℝ | ulaAuxFunc γ_f α = 0} = {-ulaAlphaStar γ_f, 0, ulaAlphaStar γ_f}) ∧
      (∀ z ∈ Set.Icc (-ulaAlphaStar γ_f / 4) (ulaAlphaStar γ_f / 4),
        0 ≤ ulaPhaseIneq 4 γ_f z ∧ 1 / γ_f ≤ ulaGainRatio 4 z) ∧
      (∀ z₁ ∈ Set.Icc (-(2 / (4 : ℝ)) * uraAlphaStar γ_f) ((2 / (4 : ℝ)) * uraAlphaStar γ_f),
        ∀ z₂ ∈ Set.Icc (-(2 / (4 : ℝ)) * uraAlphaStar γ_f) ((2 / (4 : ℝ)) * uraAlphaStar γ_f),
          1 / Real.sqrt γ_f ≤ dirichletKernelNorm 4 z₁ * dirichletKernelNorm 4 z₂ ∧
            1 / γ_f ≤ uraGainRatio 4 4 z₁ z₂) ∧
      (∀ k : Fin 5, ∃ m ∈ greedyULASetCover (ulaDiscreteCoverage 4 d lam γ_f φ),
        1 / γ_f ≤ ulaDeviationGainRatio 4 d lam (φ m) (φ k - φ m)) ∧
      (∀ S : Finset (Fin 5), IsDiscreteULACover (ulaDiscreteCoverage 4 d lam γ_f φ) S →
        (greedyULASetCover (ulaDiscreteCoverage 4 d lam γ_f φ)).card ≤ S.card) ∧
      (∀ ij : Fin 5 × Fin 5, ∃ lm ∈ greedyURASetCover (uraDiscreteCoverage 4 4 d d lam γ_f φ φ),
        1 / γ_f ≤ uraDeviationGainRatio 4 4 d d lam (φ lm.1) (φ lm.2)
          (φ ij.1 - φ lm.1) (φ ij.2 - φ lm.2)) := by
  intro γ_f d lam φ
  have hγ1 : 1 < γ_f := one_lt_degradationFactor (by norm_num : (0 : ℝ) < 3)
  have hγ2 : γ_f ≤ 2 * Real.pi := by
    have hlt4 : γ_f ≤ (10 : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp only [γ_f]
      rw [degradationFactor_def]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hsqrt10 : (10 : ℝ) ^ (1 / 2 : ℝ) ≤ 4 := by
      rw [← Real.sqrt_eq_rpow]
      have : Real.sqrt 10 ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    linarith
  have hd : 0 < d := by dsimp only [d]; norm_num
  have hlam : 0 < lam := by dsimp only [lam]; norm_num
  have hgrating : GratingLobeSpacingBound d lam (Real.pi / 2) := by
    rw [gratingLobeSpacingBound_iff]
    dsimp only [d, lam]
    rw [Real.sin_pi_div_two]
    norm_num
  have hN4 : (0 : ℕ) < 4 := by decide
  have hvis : ∀ k : Fin 5, φ k ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk4 : (k : ℝ) ≤ 4 := by
      have : (k : ℕ) ≤ 4 := Nat.lt_succ_iff.mp k.isLt
      exact_mod_cast this
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp only [φ]
    constructor <;> nlinarith
  have hmono : Monotone φ := by
    intro a b hab
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp only [φ]
    nlinarith
  refine ⟨card_initialCodebookIndex_ula_experiment,
    card_initialCodebookIndex_ura_experiment,
    hgrating,
    hγ1, hγ2, ulaAlphaStar_pos hγ1, uraAlphaStar_pos hγ1,
    (remark1_exact_three_roots_of_le_two_pi hγ1 hγ2).1, ?_, ?_,
    ula_refined_codebook_gain_guarantee hN4 hd hlam hγ1 φ hvis,
    fun S hS => ula_greedyULASetCover_optimal 4 d lam γ_f hmono hS,
    ura_refined_codebook_gain_guarantee hN4 hN4 hd hd hlam hγ1 φ φ hvis hvis⟩
  · intro z hz
    exact ⟨lemma1_ula_phase_coverage hN4 hγ1 hz,
      ulaGainRatio_ge_of_mem_lemma1_interval hN4 hγ1 hz⟩
  · intro z₁ hz₁ z₂ hz₂
    exact ⟨lemma2_ura_phase_coverage hN4 hN4 hγ1 hz₁ hz₂,
      uraGainRatio_ge_of_mem_lemma2_box hN4 hN4 hγ1 hz₁ hz₂⟩

end Papers.arxiv_2505_09162
