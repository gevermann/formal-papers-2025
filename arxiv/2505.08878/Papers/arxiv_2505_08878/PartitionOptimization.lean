module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Haim Permuter, Flavio P. Calmon, "Optimized Couplings for Watermarking
   Large Language Models", arXiv:2505.08878 (v1), https://arxiv.org/abs/2505.08878. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08878.PartitionSymmetry
public import PaperLib.Probability.Distributions.HypergeometricSampling

/-!
# Permutation Classes, Discrete Convexity, and Optimal Balanced Partitions

Formalizes uniform sampling over permutation classes (`permClassDist`), orbit decomposition of
symmetrized partition laws, discrete convexity of subset-sum $\ell^1$ deviations (`subsetL1Avg`),
and discrete Robin Hood majorization showing that nearly-balanced (and, when $k \mid m$, exact
balanced) permutation classes achieve `minimaxDetection` under standard Lean axioms.

## Main declarations and source correspondence (`arXiv:2505.08878v1`)

- §3.3 (`main_arxiv.tex` line 429) & Appendix (`appendix.tex` lines 495–521):
  `colorCounts`, `permClassDist`, `isProbDist_permClassDist`, `isCoordPermInvariant_permClassDist`,
  `comp_perm_mem_permClass_iff`, `expectedPartitionL1Dev_symmetrize_eq_sum_permClassDist`,
  `subsetL1Avg`, `expectedPartitionL1Dev_permClassDist_eq_sum_subsetL1Avg`.
- §3.3 (`\label{thm:optimal_maxmin_detection}`, optimality of $P^\star_{B^m}$) & Appendix
  (`appendix.tex` lines 508–544): `subsetL1Avg_convex`, `nearlyBalancedMultiplicity`,
  `nearlyBalancedPartitionDist`, `balancedMultiplicity`, `balancedPartitionDist`,
  `expectedPartitionL1Dev_nearlyBalanced_le_permClassDist`,
  `expectedPartitionL1Dev_balanced_le_permClassDist`,
  `worstCaseDetection_le_nearlyBalancedPartitionDist`,
  `minimaxDetection_eq_nearlyBalancedPartitionDist`,
  `worstCaseDetection_le_balancedPartitionDist`,
  `minimaxDetection_eq_balancedPartitionDist`,
  `balancedPartitionDist_two_two_eq_balancedDistFinTwo`.
-/

public section

namespace Papers.arxiv_2505_08878

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Finset Nat

section PermutationClassDist

/-- Color-multiplicity vector $s \mapsto |\{i \in \mathrm{Fin}\,m \mid b(i) = s\}|$ of a partition
sequence $b : \mathrm{Fin}\,m \to \mathrm{Fin}\,k$. -/
def colorCounts {m k : ℕ} (b : Fin m → Fin k) (s : Fin k) : ℕ :=
  #(Finset.univ.filter fun i : Fin m ↦ b i = s)

lemma colorCounts_def {m k : ℕ} (b : Fin m → Fin k) :
    colorCounts b = fun s : Fin k ↦ #(Finset.univ.filter fun i : Fin m ↦ b i = s) := by rfl

@[simp, grind =] lemma colorCounts_apply {m k : ℕ} (b : Fin m → Fin k) (s : Fin k) :
    colorCounts b s = #(Finset.univ.filter fun i : Fin m ↦ b i = s) := by rfl

/-- The color multiplicities of any $b : \mathrm{Fin}\,m \to \mathrm{Fin}\,k$ sum to $m$. -/
lemma sum_colorCounts {m k : ℕ} (b : Fin m → Fin k) :
    ∑ s : Fin k, colorCounts b s = m := by
  simpa [colorCounts_apply] using (Finset.card_eq_sum_card_fiberwise (f := b)
    (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin k)))
    (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Membership in `permClass n` is equivalent to `colorCounts b = n`. -/
lemma mem_permClass_iff_colorCounts {m k : ℕ} {n : Fin k → ℕ} {b : Fin m → Fin k} :
    b ∈ permClass n ↔ colorCounts b = n := by
  rw [mem_permClass, funext_iff]; simp [colorCounts_apply]

lemma self_mem_permClass_colorCounts {m k : ℕ} (b : Fin m → Fin k) :
    b ∈ permClass (colorCounts b) :=
  mem_permClass_iff_colorCounts.mpr rfl

lemma colorCounts_comp_perm {m k : ℕ} (b : Fin m → Fin k) (σ : Equiv.Perm (Fin m)) :
    colorCounts (b ∘ σ) = colorCounts b := by
  ext s
  simp only [colorCounts_apply, Function.comp_apply]
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h) (fun j hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩

lemma comp_perm_mem_permClass_iff {m k : ℕ} {n : Fin k → ℕ} (b : Fin m → Fin k)
    (σ : Equiv.Perm (Fin m)) : b ∘ σ ∈ permClass n ↔ b ∈ permClass n := by
  rw [mem_permClass_iff_colorCounts, mem_permClass_iff_colorCounts, colorCounts_comp_perm]

private lemma exists_perm_of_colorCounts_eq {m k : ℕ} :
    ∀ {b₁ b₂ : Fin m → Fin k}, colorCounts b₁ = colorCounts b₂ →
      ∃ σ : Equiv.Perm (Fin m), b₁ ∘ σ = b₂ := by
  induction m with
  | zero =>
    intro b₁ b₂ _
    exact ⟨1, funext fun i ↦ i.elim0⟩
  | succ m ih =>
    intro b₁ b₂ hcnt
    let s₀ : Fin k := b₂ (Fin.last m)
    have hpos : 0 < colorCounts b₁ s₀ := by
      rw [congr_fun hcnt s₀, colorCounts_apply]
      exact Finset.card_pos.mpr ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
    have hb₁j₀ : b₁ j₀ = s₀ := (Finset.mem_filter.mp hj₀).2
    let τ₁ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j₀ (Fin.last m)
    let b₁' : Fin (m + 1) → Fin k := b₁ ∘ τ₁
    have hb₁'_last : b₁' (Fin.last m) = s₀ := by simp [b₁', τ₁, hb₁j₀]
    have hcnt' : colorCounts b₁' = colorCounts b₂ := by rw [colorCounts_comp_perm, hcnt]
    have hcnt_init : colorCounts (b₁' ∘ Fin.castSucc) = colorCounts (b₂ ∘ Fin.castSucc) := by
      ext s
      have h1 := congr_fun hcnt' s
      have hsplit (f : Fin (m + 1) → Fin k) :
          colorCounts f s = colorCounts (f ∘ Fin.castSucc) s +
            if f (Fin.last m) = s then 1 else 0 := by
        simp only [colorCounts_apply, Finset.card_filter, Fin.sum_univ_castSucc,
          Function.comp_apply]
      rw [hsplit b₁', hsplit b₂, hb₁'_last] at h1
      change _ = _ + if s₀ = s then 1 else 0 at h1
      omega
    obtain ⟨σ₀, hσ₀⟩ := ih hcnt_init
    let liftPerm : Equiv.Perm (Fin (m + 1)) :=
      { toFun := Fin.lastCases (Fin.last m) (fun i ↦ (σ₀ i).castSucc)
        invFun := Fin.lastCases (Fin.last m) (fun i ↦ (σ₀.symm i).castSucc)
        left_inv := fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
        right_inv := fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i }
    refine ⟨liftPerm.trans τ₁, funext fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change b₁' (liftPerm (Fin.last m)) = s₀
      simpa [liftPerm] using hb₁'_last
    · simpa [liftPerm, b₁'] using congr_fun hσ₀ j

/-- Uniform probability distribution $P_{\mathcal{B}}$ over the permutation class `permClass n` of
partition sequences $b : \mathrm{Fin}\,m \to \mathrm{Fin}\,k$ with multiplicity vector $n$. -/
noncomputable def permClassDist {m k : ℕ} (n : Fin k → ℕ) (b : Fin m → Fin k) : ℝ :=
  if b ∈ permClass n then (#(permClass (m := m) n) : ℝ)⁻¹ else 0

lemma permClassDist_def {m k : ℕ} (n : Fin k → ℕ) :
    permClassDist (m := m) n = fun b ↦
      if b ∈ permClass n then (#(permClass (m := m) n) : ℝ)⁻¹ else 0 := by rfl

@[simp, grind =] lemma permClassDist_apply {m k : ℕ} (n : Fin k → ℕ) (b : Fin m → Fin k) :
    permClassDist n b = if b ∈ permClass n then (#(permClass (m := m) n) : ℝ)⁻¹ else 0 := by rfl

/-- Whenever $\sum_s n(s) = m$, `permClassDist n` is a valid probability distribution on
$\mathrm{Fin}\,m \to \mathrm{Fin}\,k$. -/
theorem isProbDist_permClassDist {m k : ℕ} {n : Fin k → ℕ} (hn : ∑ s, n s = m) :
    IsProbDist (permClassDist (m := m) n) := by
  have hpos : (0 : ℝ) < (#(permClass (m := m) n) : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (permClass_nonempty n hn))
  refine isProbDist_iff.mpr ⟨fun b ↦ ?_, ?_⟩
  · rw [permClassDist_apply]; split_ifs <;> positivity
  · simp_rw [permClassDist_apply]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']

/-- `permClassDist n` is invariant under all coordinate permutations $\sigma \in
\mathrm{Perm}(\mathrm{Fin}\,m)$. -/
theorem isCoordPermInvariant_permClassDist {m k : ℕ} (n : Fin k → ℕ) :
    IsCoordPermInvariant (permClassDist (m := m) n) := by
  rw [isCoordPermInvariant_iff]
  intro σ b
  simp only [permClassDist_apply, comp_perm_mem_permClass_iff]

private lemma card_perm_stabilizer_eq {m k : ℕ} (b₀ b : Fin m → Fin k)
    (hb : b ∈ permClass (colorCounts b₀)) :
    #(Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ b₀ ∘ σ = b) =
      #(Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ b₀ ∘ σ = b₀) := by
  obtain ⟨τ, hτ⟩ := exists_perm_of_colorCounts_eq (mem_permClass_iff_colorCounts.mp hb).symm
  refine Finset.card_bij (fun σ _ ↦ τ.symm.trans σ) ?_ ?_ ?_
  · intro σ hσ
    have h1 : b₀ ∘ σ = b := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩
    have hi := congr_fun h1 (τ.symm i)
    have hτi := congr_fun hτ (τ.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hτi
    simpa [Function.comp_apply, hτi] using hi
  · intro σ₁ _ σ₂ _ h
    ext i
    have hi := congr_arg (fun e : Equiv.Perm (Fin m) ↦ e (τ i)) h
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at hi
    exact congrArg Fin.val hi
  · intro σ₀ hσ₀
    have h0 : b₀ ∘ σ₀ = b₀ := (Finset.mem_filter.mp hσ₀).2
    refine ⟨τ.trans σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩, ?_⟩
    · calc
        (b₀ ∘ τ.trans σ₀) i = (b₀ ∘ σ₀) (τ i) := rfl
        _ = b₀ (τ i) := congr_fun h0 (τ i)
        _ = b i := congr_fun hτ i
    · ext i; simp

private lemma orbit_avg_eq_sum_permClassDist {m k : ℕ} (b₀ : Fin m → Fin k)
    (f : (Fin m → Fin k) → ℝ) :
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), f (b₀ ∘ σ) =
      ∑ b : Fin m → Fin k, permClassDist (colorCounts b₀) b * f b := by
  set n := colorCounts b₀
  set S₀ := #(Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ b₀ ∘ σ = b₀)
  have hfib (g : (Fin m → Fin k) → ℝ) :
      ∑ σ : Equiv.Perm (Fin m), g (b₀ ∘ σ) =
        ∑ b ∈ permClass (m := m) n, (S₀ : ℝ) * g b := by
    have h1 := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (t := permClass (m := m) n) (g := fun σ ↦ b₀ ∘ σ)
      (fun σ _ ↦ (comp_perm_mem_permClass_iff b₀ σ).mpr (self_mem_permClass_colorCounts b₀))
      (fun σ ↦ g (b₀ ∘ σ))).symm
    rw [h1]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ b₀ ∘ σ = b), g (b₀ ∘ σ) =
        ∑ _ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ b₀ ∘ σ = b), g b :=
      Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
    rw [hcongr, Finset.sum_const, card_perm_stabilizer_eq b₀ b hb, nsmul_eq_mul]
  have hcard : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) =
      (#(permClass (m := m) n) : ℝ) * (S₀ : ℝ) := by
    have h := hfib (fun _ ↦ (1 : ℝ))
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : (0 : ℝ) < (#(permClass (m := m) n) : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (permClass_nonempty n (sum_colorCounts b₀)))
  rw [hfib f, Finset.mul_sum]
  have hrew : ∑ b : Fin m → Fin k, permClassDist n b * f b =
      ∑ b ∈ permClass (m := m) n, (#(permClass (m := m) n) : ℝ)⁻¹ * f b := by
    simp_rw [permClassDist_apply, ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hrew]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hratio : (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * (S₀ : ℝ) =
      (#(permClass (m := m) n) : ℝ)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul₀ hperm_pos.ne', hcard, mul_comm (#(permClass (m := m) n) : ℝ),
      mul_assoc, mul_inv_cancel₀ hc_pos.ne', mul_one]
  calc
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * ((S₀ : ℝ) * f b)
      = ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * (S₀ : ℝ)) * f b := by ring
    _ = (#(permClass (m := m) n) : ℝ)⁻¹ * f b := by rw [hratio]

/-- Orbit decomposition: the expected $\ell^1$ deviation under `symmetrizePartitionDist PB` equals
the $P_B$-weighted average of `expectedPartitionL1Dev q (permClassDist (colorCounts b₀))`. -/
theorem expectedPartitionL1Dev_symmetrize_eq_sum_permClassDist {m k : ℕ}
    (q : Fin m → ℝ) (PB : (Fin m → Fin k) → ℝ) :
    expectedPartitionL1Dev q (symmetrizePartitionDist PB) =
      ∑ b₀ : Fin m → Fin k, PB b₀ *
        expectedPartitionL1Dev q (permClassDist (colorCounts b₀)) := by
  rw [expectedPartitionL1Dev_apply]
  simp_rw [symmetrizePartitionDist_apply, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (σ : Equiv.Perm (Fin m)) :
      ∑ b : Fin m → Fin k, PB (b ∘ σ) * partitionL1Dev q b =
        ∑ b₀ : Fin m → Fin k, PB b₀ * partitionL1Dev q (b₀ ∘ σ.symm) := by
    rw [← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl (Fin k)))]
    refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
    have hb : Equiv.arrowCongr σ (Equiv.refl (Fin k)) b₀ = b₀ ∘ σ.symm := rfl
    have hb' : (b₀ ∘ σ.symm) ∘ σ = b₀ := by ext i; simp
    rw [hb, hb']
  simp_rw [hinner]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))]
  simp only [Equiv.inv_apply, Equiv.Perm.inv_def]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  calc
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
        (PB b₀ * ∑ σ : Equiv.Perm (Fin m), partitionL1Dev q (b₀ ∘ σ))
      = PB b₀ * ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin m), partitionL1Dev q (b₀ ∘ σ)) := by ring
    _ = PB b₀ * expectedPartitionL1Dev q (permClassDist (colorCounts b₀)) := by
        rw [orbit_avg_eq_sum_permClassDist, expectedPartitionL1Dev_apply]

end PermutationClassDist

section DiscreteConvexity

/-- Expected single-color $\ell^1$ deviation
$\Phi(q, k, N) = \frac{1}{m!} \sum_{\sigma \in \mathfrak{S}_m} \bigl|\sum_{i < N} q(\sigma(i)) -
\frac{1}{k}\bigr|$ of a uniformly random $N$-subset under token weights $q : \mathrm{Fin}\,m \to
\mathbb{R}$. -/
noncomputable def subsetL1Avg {m : ℕ} (q : Fin m → ℝ) (k N : ℕ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin m),
      |(∑ i : Fin m, if i.1 < N then q (σ i) else 0) - (k : ℝ)⁻¹|

lemma subsetL1Avg_def {m : ℕ} (q : Fin m → ℝ) (k N : ℕ) :
    subsetL1Avg q k N = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin m),
        |(∑ i : Fin m, if i.1 < N then q (σ i) else 0) - (k : ℝ)⁻¹| := by rfl

@[simp, grind =] lemma subsetL1Avg_apply {m : ℕ} (q : Fin m → ℝ) (k N : ℕ) :
    subsetL1Avg q k N = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin m),
        |(∑ i : Fin m, if i.1 < N then q (σ i) else 0) - (k : ℝ)⁻¹| := by rfl

private lemma card_filter_lt_eq {m N : ℕ} (hN : N ≤ m) :
    #(Finset.univ.filter fun i : Fin m ↦ i.1 < N) = N := by
  trans #(Finset.univ : Finset (Fin N))
  · refine Finset.card_bij
      (fun (i : Fin m) hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin N))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
      (fun j _ ↦ ⟨⟨j.1, j.2.trans_le hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
  · simp

/-- Expected partition $\ell^1$ deviation on `permClassDist n` decomposes into the sum of
`subsetL1Avg q k (n s)` across colors $s \in \mathrm{Fin}\,k$. -/
theorem expectedPartitionL1Dev_permClassDist_eq_sum_subsetL1Avg {m k : ℕ}
    (q : Fin m → ℝ) {n : Fin k → ℕ} (hn : ∑ s, n s = m) :
    expectedPartitionL1Dev q (permClassDist n) = ∑ s : Fin k, subsetL1Avg q k (n s) := by
  obtain ⟨b₀, hb₀⟩ := permClass_nonempty (m := m) n hn
  have hcnt₀ : colorCounts b₀ = n := mem_permClass_iff_colorCounts.mp hb₀
  rw [← hcnt₀, expectedPartitionL1Dev_apply, ← orbit_avg_eq_sum_permClassDist b₀]
  simp_rw [partitionL1Dev_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  set N := colorCounts b₀ s
  have hNs : N ≤ m := by
    have := Finset.single_le_sum (fun u _ ↦ Nat.zero_le (colorCounts b₀ u)) (Finset.mem_univ s)
    rwa [sum_colorCounts b₀] at this
  let c₁ : Fin m → Fin 2 := fun i ↦ if b₀ i = s then 0 else 1
  let c₂ : Fin m → Fin 2 := fun i ↦ if i.1 < N then 0 else 1
  have hc_eq : colorCounts c₁ = colorCounts c₂ := by
    have h0₁ : colorCounts c₁ 0 = N := by
      rw [colorCounts_apply, show N = #(Finset.univ.filter fun i : Fin m ↦ b₀ i = s) from
        colorCounts_apply b₀ s]
      congr 1; ext i; simp [c₁]
    have h0₂ : colorCounts c₂ 0 = N := by
      rw [colorCounts_apply]
      have hf : (Finset.univ.filter fun i : Fin m ↦ c₂ i = 0) =
          Finset.univ.filter (fun i : Fin m ↦ i.1 < N) := by ext i; simp [c₂]
      rw [hf, card_filter_lt_eq hNs]
    have hs₁ := sum_colorCounts c₁; rw [Fin.sum_univ_two, h0₁] at hs₁
    have hs₂ := sum_colorCounts c₂; rw [Fin.sum_univ_two, h0₂] at hs₂
    ext u
    fin_cases u
    · exact h0₁.trans h0₂.symm
    · dsimp; omega
  obtain ⟨τ₀, hτ₀⟩ := exists_perm_of_colorCounts_eq hc_eq
  have hiff (i : Fin m) : b₀ (τ₀ i) = s ↔ i.1 < N := by
    have hi := congr_fun hτ₀ i
    simp only [Function.comp_apply, c₁, c₂] at hi
    by_cases h1 : b₀ (τ₀ i) = s <;> by_cases h2 : i.1 < N
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · simp [h1, h2] at hi
    · simp [h1, h2] at hi
    · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
  rw [subsetL1Avg_apply]; congr 1
  let e : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) :=
    { toFun := fun ρ ↦ ρ.symm.trans τ₀
      invFun := fun σ ↦ τ₀.trans σ.symm
      left_inv := fun ρ ↦ by ext i; simp
      right_inv := fun σ ↦ by ext i; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [unifProbDist_apply, Fintype.card_fin]
  congr 2
  rw [partitionDist_apply, ← Equiv.sum_comp ρ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he_app : b₀ (e ρ (ρ i)) = b₀ (τ₀ i) := by simp [e]
  by_cases hi : i.1 < N
  · have hbs : (b₀ ∘ e ρ) (ρ i) = s := by
      rw [Function.comp_apply, he_app]; exact (hiff i).mpr hi
    rw [Set.indicator_of_mem hbs, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  · have hbn : (b₀ ∘ e ρ) (ρ i) ≠ s := by
      rw [Function.comp_apply, he_app]; exact mt (hiff i).mp hi
    rw [Set.indicator_of_notMem hbn, ite_eq_right_iff.mpr fun h ↦ absurd h hi]

private lemma abs_add_pair_le {y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |y + a| + |y + b| ≤ |y| + |y + a + b| := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg hy,
      abs_of_nonneg (by linarith)]
    linarith
  · rcases le_total (y + a + b) 0 with hyab | hyab
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos hy,
        abs_of_nonpos hyab]
      linarith
    · rw [abs_of_nonpos hy, abs_of_nonneg hyab]
      rcases le_total 0 (y + a) with hya | hya <;> rcases le_total 0 (y + b) with hyb | hyb
      · rw [abs_of_nonneg hya, abs_of_nonneg hyb]; linarith
      · rw [abs_of_nonneg hya, abs_of_nonpos hyb]; linarith
      · rw [abs_of_nonpos hya, abs_of_nonneg hyb]; linarith
      · rw [abs_of_nonpos hya, abs_of_nonpos hyb]; linarith

private lemma sum_prefix_succ {m : ℕ} (f : Fin m → ℝ) {N : ℕ} (hN : N < m) :
    (∑ i : Fin m, if i.1 < N + 1 then f i else 0) =
      (∑ i : Fin m, if i.1 < N then f i else 0) + f ⟨N, hN⟩ := by
  let u : Fin m := ⟨N, hN⟩
  have hpt (i : Fin m) : (if i.1 < N + 1 then f i else 0) =
      (if i.1 < N then f i else 0) + (if i = u then f i else 0) := by
    by_cases hiu : i = u
    · subst hiu; simp [u]
    · have hval : i.1 ≠ N := fun h ↦ hiu (Fin.ext h)
      have hiff : (i.1 < N + 1) ↔ (i.1 < N) := by omega
      simp [hiu, hiff]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ u f]
  simp [u]

/-- Discrete convexity of `subsetL1Avg` in the subset cardinality $N$ for nonnegative weights
$q$. -/
theorem subsetL1Avg_convex {m : ℕ} {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) (k : ℕ)
    {N : ℕ} (hN : N + 2 ≤ m) :
    2 * subsetL1Avg q k (N + 1) ≤ subsetL1Avg q k N + subsetL1Avg q k (N + 2) := by
  let u : Fin m := ⟨N, by omega⟩
  let v : Fin m := ⟨N + 1, by omega⟩
  let e : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) :=
    { toFun := fun σ ↦ (Equiv.swap u v).trans σ
      invFun := fun σ ↦ (Equiv.swap u v).trans σ
      left_inv := fun σ ↦ by ext i; simp
      right_inv := fun σ ↦ by ext i; simp }
  simp only [subsetL1Avg_apply]
  have he_sum : (∑ σ : Equiv.Perm (Fin m),
      |(∑ i : Fin m, if i.1 < N + 1 then q (e σ i) else 0) - (k : ℝ)⁻¹|) =
      ∑ σ : Equiv.Perm (Fin m),
        |(∑ i : Fin m, if i.1 < N + 1 then q (σ i) else 0) - (k : ℝ)⁻¹| :=
    Equiv.sum_comp e
      (fun σ ↦ |(∑ i : Fin m, if i.1 < N + 1 then q (σ i) else 0) - (k : ℝ)⁻¹|)
  have h2 : 2 * ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin m),
        |(∑ i : Fin m, if i.1 < N + 1 then q (σ i) else 0) - (k : ℝ)⁻¹|) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
        ((∑ σ : Equiv.Perm (Fin m),
            |(∑ i : Fin m, if i.1 < N + 1 then q (σ i) else 0) - (k : ℝ)⁻¹|) +
         (∑ σ : Equiv.Perm (Fin m),
            |(∑ i : Fin m, if i.1 < N + 1 then q (e σ i) else 0) - (k : ℝ)⁻¹|)) := by
    rw [he_sum]; ring
  rw [h2, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_) (by positivity)
  set S := ∑ i : Fin m, if i.1 < N then q (σ i) else 0
  have hSe : (∑ i : Fin m, if i.1 < N then q (e σ i) else 0) = S := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.1 < N
    · have hiu : i ≠ u := fun h ↦ by subst h; dsimp [u] at hi; omega
      have hiv : i ≠ v := fun h ↦ by subst h; dsimp [v] at hi; omega
      simp [hi, e, Equiv.swap_apply_of_ne_of_ne hiu hiv]
    · simp [hi]
  have h1 : (∑ i : Fin m, if i.1 < N + 1 then q (σ i) else 0) = S + q (σ u) :=
    sum_prefix_succ (fun i ↦ q (σ i)) (by omega)
  have h1e : (∑ i : Fin m, if i.1 < N + 1 then q (e σ i) else 0) = S + q (σ v) := by
    rw [sum_prefix_succ (fun i ↦ q (e σ i)) (by omega), hSe]
    change S + q (e σ u) = S + q (σ v)
    simp [e]
  have h12 : (∑ i : Fin m, if i.1 < N + 2 then q (σ i) else 0) = S + q (σ u) + q (σ v) := by
    rw [sum_prefix_succ (fun i ↦ q (σ i)) (by omega), h1]
  rw [h1, h1e, h12,
    show S + q (σ u) - (k : ℝ)⁻¹ = (S - (k : ℝ)⁻¹) + q (σ u) by ring,
    show S + q (σ v) - (k : ℝ)⁻¹ = (S - (k : ℝ)⁻¹) + q (σ v) by ring,
    show S + q (σ u) + q (σ v) - (k : ℝ)⁻¹ = (S - (k : ℝ)⁻¹) + q (σ u) + q (σ v) by ring]
  exact abs_add_pair_le (hq (σ u)) (hq (σ v))

private lemma subsetL1Avg_diff_mono {m : ℕ} {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) (k : ℕ) :
    ∀ {a b : ℕ}, a ≤ b → b + 1 ≤ m →
      subsetL1Avg q k (a + 1) - subsetL1Avg q k a ≤
        subsetL1Avg q k (b + 1) - subsetL1Avg q k b := by
  intro a b hab hbm
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ b ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have h2 := subsetL1Avg_convex hq k (N := b) hbm
      linarith

private lemma subsetL1Avg_robinHood {m : ℕ} {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) (k : ℕ)
    {a b : ℕ} (hab : a + 2 ≤ b) (hbm : b ≤ m) :
    subsetL1Avg q k (a + 1) + subsetL1Avg q k (b - 1) ≤
      subsetL1Avg q k a + subsetL1Avg q k b := by
  have h := subsetL1Avg_diff_mono hq k (a := a) (b := b - 1) (by omega) (by omega)
  rw [show b - 1 + 1 = b by omega] at h
  linarith

end DiscreteConvexity

section OptimalPartition

/-- Nearly-balanced multiplicity vector $s \mapsto \lfloor (m + s) / k \rfloor$ on
$\mathrm{Fin}\,k$, taking values in $\{\lfloor m / k \rfloor, \lfloor m / k \rfloor + 1\}$ and
summing to $m$. -/
def nearlyBalancedMultiplicity (m k : ℕ) (s : Fin k) : ℕ := (m + s.1) / k

lemma nearlyBalancedMultiplicity_def (m k : ℕ) :
    nearlyBalancedMultiplicity m k = fun s : Fin k ↦ (m + s.1) / k := by rfl

@[simp, grind =] lemma nearlyBalancedMultiplicity_apply (m k : ℕ) (s : Fin k) :
    nearlyBalancedMultiplicity m k s = (m + s.1) / k := by rfl

/-- For $1 \le k$, `nearlyBalancedMultiplicity m k` sums to $m$. -/
theorem sum_nearlyBalancedMultiplicity (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ s : Fin k, nearlyBalancedMultiplicity m k s = m := by
  rcases k with _ | k'
  · omega
  induction m with
  | zero =>
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [nearlyBalancedMultiplicity_apply, zero_add]
    exact Nat.div_eq_of_lt s.2
  | succ m ih =>
    simp only [nearlyBalancedMultiplicity_apply] at ih ⊢
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    have hlast : (m + 1 + k') / (k' + 1) = (m + 0) / (k' + 1) + 1 := by
      rw [show m + 1 + k' = m + (k' + 1) by omega, Nat.add_div_right m (Nat.succ_pos k'), add_zero]
    have hinit : ∑ i : Fin k', (m + 1 + (Fin.castSucc i).1) / (k' + 1) =
        ∑ i : Fin k', (m + (Fin.succ i).1) / (k' + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.val_castSucc, Fin.val_succ, show m + 1 + i.1 = m + (i.1 + 1) by omega]
    rw [hinit, hlast, ← add_assoc, add_comm _ ((m + 0) / (k' + 1))]
    have hsucc := Fin.sum_univ_succ (fun s : Fin (k' + 1) ↦ (m + s.1) / (k' + 1))
    rw [Fin.val_zero] at hsucc
    rw [← hsucc, ih]

lemma nearlyBalancedMultiplicity_bounds {m k : ℕ} (s : Fin k) :
    m / k ≤ nearlyBalancedMultiplicity m k s ∧
      nearlyBalancedMultiplicity m k s ≤ m / k + 1 := by
  rcases k with _ | k'
  · exact s.elim0
  rw [nearlyBalancedMultiplicity_apply]
  refine ⟨Nat.div_le_div_right (Nat.le_add_right m s.1), ?_⟩
  calc
    (m + s.1) / (k' + 1) ≤ (m + (k' + 1)) / (k' + 1) :=
      Nat.div_le_div_right (by have := s.2; omega)
    _ = m / (k' + 1) + 1 := Nat.add_div_right m (Nat.succ_pos k')

lemma nearlyBalancedMultiplicity_diff_le_one {m k : ℕ} (s₁ s₂ : Fin k) :
    nearlyBalancedMultiplicity m k s₂ ≤ nearlyBalancedMultiplicity m k s₁ + 1 := by
  have h1 := (nearlyBalancedMultiplicity_bounds (m := m) s₁).1
  have h2 := (nearlyBalancedMultiplicity_bounds (m := m) s₂).2
  omega

/-- Uniform probability distribution over `permClass (nearlyBalancedMultiplicity m k)`. -/
noncomputable def nearlyBalancedPartitionDist (m k : ℕ) : (Fin m → Fin k) → ℝ :=
  permClassDist (nearlyBalancedMultiplicity m k)

lemma nearlyBalancedPartitionDist_def (m k : ℕ) :
    nearlyBalancedPartitionDist m k = permClassDist (nearlyBalancedMultiplicity m k) := by rfl

@[simp, grind =] lemma nearlyBalancedPartitionDist_apply (m k : ℕ) (b : Fin m → Fin k) :
    nearlyBalancedPartitionDist m k b = permClassDist (nearlyBalancedMultiplicity m k) b := by rfl

/-- For $1 \le k$, `nearlyBalancedPartitionDist m k` is a valid probability distribution. -/
theorem isProbDist_nearlyBalancedPartitionDist (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IsProbDist (nearlyBalancedPartitionDist m k) :=
  isProbDist_permClassDist (sum_nearlyBalancedMultiplicity m hk)

/-- `nearlyBalancedPartitionDist m k` is coordinate-permutation invariant. -/
theorem isCoordPermInvariant_nearlyBalancedPartitionDist (m k : ℕ) :
    IsCoordPermInvariant (nearlyBalancedPartitionDist m k) :=
  isCoordPermInvariant_permClassDist (nearlyBalancedMultiplicity m k)

/-- Exact balanced multiplicity vector $s \mapsto m / k$ on $\mathrm{Fin}\,k$. -/
def balancedMultiplicity (m k : ℕ) : Fin k → ℕ := fun _ ↦ m / k

lemma balancedMultiplicity_def (m k : ℕ) : balancedMultiplicity m k = fun _ ↦ m / k := by rfl

@[simp, grind =] lemma balancedMultiplicity_apply (m k : ℕ) (s : Fin k) :
    balancedMultiplicity m k s = m / k := by rfl

/-- When $k \mid m$, `balancedMultiplicity m k` sums to $m$. -/
theorem sum_balancedMultiplicity {m k : ℕ} (hdvd : k ∣ m) :
    ∑ s : Fin k, balancedMultiplicity m k s = m := by
  simp only [balancedMultiplicity_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  exact Nat.mul_div_cancel' hdvd

/-- Uniform probability distribution $P^\star_{B^m}$ over the balanced permutation class of
sequences in $\mathrm{Fin}\,m \to \mathrm{Fin}\,k$ containing $m / k$ occurrences of each symbol. -/
noncomputable def balancedPartitionDist (m k : ℕ) : (Fin m → Fin k) → ℝ :=
  permClassDist (balancedMultiplicity m k)

lemma balancedPartitionDist_def (m k : ℕ) :
    balancedPartitionDist m k = permClassDist (balancedMultiplicity m k) := by rfl

@[simp, grind =] lemma balancedPartitionDist_apply (m k : ℕ) (b : Fin m → Fin k) :
    balancedPartitionDist m k b = permClassDist (balancedMultiplicity m k) b := by rfl

/-- When $k \mid m$, `balancedPartitionDist m k` is a valid probability distribution on
$\mathrm{Fin}\,m \to \mathrm{Fin}\,k$. -/
theorem isProbDist_balancedPartitionDist {m k : ℕ} (hdvd : k ∣ m) :
    IsProbDist (balancedPartitionDist m k) :=
  isProbDist_permClassDist (sum_balancedMultiplicity hdvd)

/-- `balancedPartitionDist m k` is coordinate-permutation invariant. -/
theorem isCoordPermInvariant_balancedPartitionDist (m k : ℕ) :
    IsCoordPermInvariant (balancedPartitionDist m k) :=
  isCoordPermInvariant_permClassDist (balancedMultiplicity m k)

/-- When $k \mid m$, `nearlyBalancedMultiplicity m k` coincides with `balancedMultiplicity m k`. -/
lemma nearlyBalancedMultiplicity_eq_balancedMultiplicity {m k : ℕ} (hdvd : k ∣ m) :
    nearlyBalancedMultiplicity m k = balancedMultiplicity m k := by
  ext s
  rcases k with _ | k'
  · exact s.elim0
  obtain ⟨q, rfl⟩ := hdvd
  rw [nearlyBalancedMultiplicity_apply, balancedMultiplicity_apply,
    Nat.mul_add_div (Nat.succ_pos k'), Nat.div_eq_of_lt s.2, add_zero,
    Nat.mul_div_right q (Nat.succ_pos k')]

/-- When $k \mid m$, `nearlyBalancedPartitionDist m k` equals `balancedPartitionDist m k`. -/
lemma nearlyBalancedPartitionDist_eq_balancedPartitionDist {m k : ℕ} (hdvd : k ∣ m) :
    nearlyBalancedPartitionDist m k = balancedPartitionDist m k := by
  rw [nearlyBalancedPartitionDist_def, balancedPartitionDist_def,
    nearlyBalancedMultiplicity_eq_balancedMultiplicity hdvd]

/-- On $m = k = 2$, `balancedPartitionDist 2 2` coincides with `balancedDistFinTwo`. -/
theorem balancedPartitionDist_two_two_eq_balancedDistFinTwo :
    balancedPartitionDist 2 2 = balancedDistFinTwo := by
  have hmem (b : Fin 2 → Fin 2) :
      b ∈ permClass (balancedMultiplicity 2 2) ↔ b 0 ≠ b 1 := by
    rw [mem_permClass]
    have hf (s : Fin 2) :
        #(Finset.univ.filter fun i : Fin 2 ↦ b i = s) =
          (if b 0 = s then 1 else 0) + (if b 1 = s then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_two]
    simp_rw [hf, balancedMultiplicity_apply]
    generalize b 0 = s₀; generalize b 1 = s₁
    fin_cases s₀ <;> fin_cases s₁ <;> decide
  have hcard : #(permClass (m := 2) (balancedMultiplicity 2 2)) = 2 := by
    have h := card_permClass_mul_prod_factorial (m := 2) (balancedMultiplicity 2 2)
      (sum_balancedMultiplicity (by decide))
    rw [Fin.prod_univ_two, balancedMultiplicity_apply] at h
    norm_num [Nat.factorial] at h
    exact h
  ext b
  rw [balancedPartitionDist_apply, permClassDist_apply, balancedDistFinTwo_apply, hcard]
  by_cases hb : b 0 ≠ b 1
  · simp [hb, hmem]
  · simp [hb, hmem]

private lemma sum_pair_erase {k : ℕ} {M : Type*} [AddCommMonoid M]
    {s₁ s₂ : Fin k} (hs₁₂ : s₁ ≠ s₂) (g : Fin k → M) :
    ∑ s : Fin k, g s = g s₁ + g s₂ + ∑ s ∈ (Finset.univ.erase s₁).erase s₂, g s := by
  have hs₂_mem : s₂ ∈ Finset.univ.erase s₁ :=
    Finset.mem_erase.mpr ⟨hs₁₂.symm, Finset.mem_univ s₂⟩
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ s₁),
    ← Finset.add_sum_erase (Finset.univ.erase s₁) g hs₂_mem, add_assoc]

private lemma sum_nearly_balanced_eq {m k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) {n : Fin k → ℕ}
    (hn : ∑ s, n s = m) (hbal : ∀ s₁ s₂ : Fin k, n s₂ ≤ n s₁ + 1) :
    ∑ s : Fin k, f (n s) =
      ((m % k : ℕ) : ℝ) * f (m / k + 1) + ((k - m % k : ℕ) : ℝ) * f (m / k) := by
  have hbounds (s : Fin k) : m / k ≤ n s ∧ n s ≤ m / k + 1 := by
    constructor
    · by_contra! hlt
      have hall (u : Fin k) : n u ≤ m / k := by have := hbal s u; omega
      have h1 : ∑ u ∈ Finset.univ.erase s, n u ≤ ∑ _ ∈ Finset.univ.erase s, (m / k) :=
        Finset.sum_le_sum fun u _ ↦ hall u
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul] at h1
      have h2 := Finset.add_sum_erase Finset.univ n (Finset.mem_univ s)
      have h3 : (k - 1) * (m / k) + (m / k) = k * (m / k) := by
        rcases k with _ | k'; · omega
        simp [Nat.succ_mul]
      have hkle : k * (m / k) ≤ m := Nat.mul_div_le m k
      omega
    · by_contra! hgt
      have hall (u : Fin k) : m / k + 1 ≤ n u := by have := hbal u s; omega
      have hsum_ge : k * (m / k + 1) ≤ ∑ u : Fin k, n u := by
        simpa [Finset.sum_const, smul_eq_mul] using
          (Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hall u)
      have hmod := Nat.div_add_mod m k
      have hlt_mod : m % k < k := Nat.mod_lt m hk
      have hmul : k * (m / k + 1) = k * (m / k) + k := Nat.mul_add_one k (m / k)
      omega
  set A := Finset.univ.filter fun s : Fin k ↦ n s = m / k + 1
  have hns (s : Fin k) : n s = m / k + if s ∈ A then 1 else 0 := by
    have hb := hbounds s
    by_cases hs : n s = m / k + 1
    · simp [A, hs]
    · have heq : n s = m / k := by omega
      simp [A, heq]
  have hcardA : #A = m % k := by
    have hsum := hn
    conv_lhs at hsum => rhs; ext s; rw [hns s]
    have hones : (∑ x : Fin k, if x ∈ A then 1 else 0) = #A := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      hones] at hsum
    have hmod := Nat.div_add_mod m k
    omega
  have hcardAc : #(Aᶜ : Finset (Fin k)) = k - m % k := by
    rw [Finset.card_compl, Fintype.card_fin, hcardA]
  rw [← Finset.sum_add_sum_compl A]
  have h1 : ∑ s ∈ A, f (n s) = ((m % k : ℕ) : ℝ) * f (m / k + 1) := by
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2],
      Finset.sum_const, hcardA, nsmul_eq_mul]
  have h2 : ∑ s ∈ Aᶜ, f (n s) = ((k - m % k : ℕ) : ℝ) * f (m / k) := by
    rw [Finset.sum_congr rfl fun s hs ↦ by
        have hnot : n s ≠ m / k + 1 := fun h ↦ Finset.mem_compl.mp hs
          (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
        have hb := hbounds s
        rw [show n s = m / k by omega],
      Finset.sum_const, hcardAc, nsmul_eq_mul]
  rw [h1, h2]

/-- Discrete Robin Hood majorization: for any nonnegative token weights $q : \mathrm{Fin}\,m \to
\mathbb{R}$ and any multiplicity vector $n : \mathrm{Fin}\,k \to \mathbb{N}$ summing to $m$,
`nearlyBalancedPartitionDist m k` minimizes `expectedPartitionL1Dev q`. -/
theorem expectedPartitionL1Dev_nearlyBalanced_le_permClassDist {m k : ℕ} (hk : 1 ≤ k)
    {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) {n : Fin k → ℕ} (hn : ∑ s, n s = m) :
    expectedPartitionL1Dev q (nearlyBalancedPartitionDist m k) ≤
      expectedPartitionL1Dev q (permClassDist n) := by
  rw [nearlyBalancedPartitionDist_def,
    expectedPartitionL1Dev_permClassDist_eq_sum_subsetL1Avg q (sum_nearlyBalancedMultiplicity m hk),
    expectedPartitionL1Dev_permClassDist_eq_sum_subsetL1Avg q hn]
  suffices ∀ E : ℕ, ∀ u : Fin k → ℕ, ∑ s, u s = m → ∑ s, u s ^ 2 = E →
      ∑ s : Fin k, subsetL1Avg q k (nearlyBalancedMultiplicity m k s) ≤
        ∑ s : Fin k, subsetL1Avg q k (u s) from
    this _ n hn rfl
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro u hu hE
    by_cases hbal : ∀ s₁ s₂ : Fin k, u s₂ ≤ u s₁ + 1
    · rw [sum_nearly_balanced_eq hk (subsetL1Avg q k) (sum_nearlyBalancedMultiplicity m hk)
          nearlyBalancedMultiplicity_diff_le_one,
        sum_nearly_balanced_eq hk (subsetL1Avg q k) hu hbal]
    · push Not at hbal
      obtain ⟨s₁, s₂, hlt⟩ := hbal
      have hs₁₂ : s₁ ≠ s₂ := fun h ↦ by subst h; omega
      let u' : Fin k → ℕ := Function.update (Function.update u s₁ (u s₁ + 1)) s₂ (u s₂ - 1)
      have hu's₂ : u' s₂ = u s₂ - 1 := by simp [u']
      have hu's₁ : u' s₁ = u s₁ + 1 := by simp [u', Function.update_of_ne hs₁₂]
      have hu'o (s : Fin k) (h1 : s ≠ s₁) (h2 : s ≠ s₂) : u' s = u s := by
        simp [u', Function.update_of_ne h2, Function.update_of_ne h1]
      have hrest_nat : ∑ s ∈ (Finset.univ.erase s₁).erase s₂, u' s =
          ∑ s ∈ (Finset.univ.erase s₁).erase s₂, u s :=
        Finset.sum_congr rfl fun s hs ↦
          hu'o s (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1 (Finset.mem_erase.mp hs).1
      have hrest_sq : ∑ s ∈ (Finset.univ.erase s₁).erase s₂, u' s ^ 2 =
          ∑ s ∈ (Finset.univ.erase s₁).erase s₂, u s ^ 2 :=
        Finset.sum_congr rfl fun s hs ↦ by
          rw [hu'o s (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
            (Finset.mem_erase.mp hs).1]
      have hrest_real : ∑ s ∈ (Finset.univ.erase s₁).erase s₂, subsetL1Avg q k (u' s) =
          ∑ s ∈ (Finset.univ.erase s₁).erase s₂, subsetL1Avg q k (u s) :=
        Finset.sum_congr rfl fun s hs ↦ by
          rw [hu'o s (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
            (Finset.mem_erase.mp hs).1]
      have hu'_sum : ∑ s : Fin k, u' s = m := by
        have hsp1 := sum_pair_erase hs₁₂ u'
        have hsp2 := sum_pair_erase hs₁₂ u
        rw [hrest_nat, hu's₁, hu's₂] at hsp1
        omega
      have hE_lt : ∑ s : Fin k, u' s ^ 2 < E := by
        rw [← hE, sum_pair_erase hs₁₂ (fun s ↦ u' s ^ 2), sum_pair_erase hs₁₂ (fun s ↦ u s ^ 2),
          hrest_sq, hu's₁, hu's₂]
        have hsq : (u s₁ + 1) ^ 2 + (u s₂ - 1) ^ 2 < u s₁ ^ 2 + u s₂ ^ 2 := by
          obtain ⟨d, hd⟩ : ∃ d, u s₂ = u s₁ + 2 + d := ⟨u s₂ - (u s₁ + 2), by omega⟩
          rw [hd, show u s₁ + 2 + d - 1 = u s₁ + 1 + d by omega]
          nlinarith
        omega
      have hus₂_le : u s₂ ≤ m := by
        have := Finset.single_le_sum (fun s _ ↦ Nat.zero_le (u s)) (Finset.mem_univ s₂)
        omega
      have hphi_le : ∑ s : Fin k, subsetL1Avg q k (u' s) ≤
          ∑ s : Fin k, subsetL1Avg q k (u s) := by
        rw [sum_pair_erase hs₁₂ (fun s ↦ subsetL1Avg q k (u' s)),
          sum_pair_erase hs₁₂ (fun s ↦ subsetL1Avg q k (u s)), hrest_real, hu's₁, hu's₂]
        linarith [subsetL1Avg_robinHood hq k (by omega : u s₁ + 2 ≤ u s₂) hus₂_le]
      exact (ih _ hE_lt u' hu'_sum rfl).trans hphi_le

/-- When $k \mid m$, `balancedPartitionDist m k` minimizes `expectedPartitionL1Dev q` over all
permutation classes `permClassDist n`. -/
theorem expectedPartitionL1Dev_balanced_le_permClassDist {m k : ℕ} (hk : 1 ≤ k) (hdvd : k ∣ m)
    {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) {n : Fin k → ℕ} (hn : ∑ s, n s = m) :
    expectedPartitionL1Dev q (balancedPartitionDist m k) ≤
      expectedPartitionL1Dev q (permClassDist n) := by
  rw [← nearlyBalancedPartitionDist_eq_balancedPartitionDist hdvd]
  exact expectedPartitionL1Dev_nearlyBalanced_le_permClassDist hk hq hn

/-- Global optimality of `nearlyBalancedPartitionDist m k`: for every partition probability
distribution $P_B$ on $\mathrm{Fin}\,m \to \mathrm{Fin}\,k$,
`worstCaseDetection lam PB ≤ worstCaseDetection lam (nearlyBalancedPartitionDist m k)`. -/
theorem worstCaseDetection_le_nearlyBalancedPartitionDist {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1)
    {PB : (Fin m → Fin k) → ℝ} (hPB : IsProbDist PB) :
    worstCaseDetection lam PB ≤
      worstCaseDetection lam (nearlyBalancedPartitionDist m k) := by
  have hneX : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hneS : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hlo' : (Fintype.card (Fin m) : ℝ)⁻¹ ≤ lam := by simpa using hlo
  have hsymPB := isProbDist_symmetrizePartitionDist hPB
  have hnbPB := isProbDist_nearlyBalancedPartitionDist m hk
  refine (worstCaseDetection_le_symmetrizePartitionDist hlo' hPB).trans ?_
  rw [worstCaseDetection_eq_sub_worstCaseL1Dev hlo' hsymPB,
    worstCaseDetection_eq_sub_worstCaseL1Dev hlo' hnbPB,
    worstCaseL1Dev_eq_expectedPartitionL1Dev_adversarialDist hm hlo hhi hsymPB
      (isCoordPermInvariant_symmetrizePartitionDist PB),
    worstCaseL1Dev_eq_expectedPartitionL1Dev_adversarialDist hm hlo hhi hnbPB
      (isCoordPermInvariant_nearlyBalancedPartitionDist m k)]
  have hq_nn := (isBoundedInfDist_adversarialDist hm hlo hhi).isProbDist.nonneg
  have hge : expectedPartitionL1Dev (adversarialDist m lam) (nearlyBalancedPartitionDist m k) ≤
      expectedPartitionL1Dev (adversarialDist m lam) (symmetrizePartitionDist PB) := by
    rw [expectedPartitionL1Dev_symmetrize_eq_sum_permClassDist]
    calc
      expectedPartitionL1Dev (adversarialDist m lam) (nearlyBalancedPartitionDist m k)
        = ∑ b₀ : Fin m → Fin k, PB b₀ *
            expectedPartitionL1Dev (adversarialDist m lam) (nearlyBalancedPartitionDist m k) := by
            rw [← Finset.sum_mul, hPB.sum_eq_one, one_mul]
      _ ≤ ∑ b₀ : Fin m → Fin k, PB b₀ *
            expectedPartitionL1Dev (adversarialDist m lam) (permClassDist (colorCounts b₀)) :=
          Finset.sum_le_sum fun b₀ _ ↦ mul_le_mul_of_nonneg_left
            (expectedPartitionL1Dev_nearlyBalanced_le_permClassDist hk hq_nn (sum_colorCounts b₀))
            (hPB.nonneg b₀)
  simp only [Fintype.card_fin]
  linarith

/-- For all $1 \le m$, $1 \le k$, and $m^{-1} \le \lambda \le 1$, `nearlyBalancedPartitionDist m k`
achieves `minimaxDetection (Fin m) (Fin k) lam`. -/
theorem minimaxDetection_eq_nearlyBalancedPartitionDist {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1) :
    minimaxDetection (Fin m) (Fin k) lam =
      worstCaseDetection lam (nearlyBalancedPartitionDist m k) ∧
      minimaxDetection (Fin m) (Fin k) lam =
        1 - 1 / (2 * (k : ℝ)) -
          (1 / 4 : ℝ) * expectedPartitionL1Dev (adversarialDist m lam)
            (nearlyBalancedPartitionDist m k) := by
  have hneX : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hneS : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hlo' : (Fintype.card (Fin m) : ℝ)⁻¹ ≤ lam := by simpa using hlo
  have hnbPB := isProbDist_nearlyBalancedPartitionDist m hk
  have hmax : minimaxDetection (Fin m) (Fin k) lam =
      worstCaseDetection lam (nearlyBalancedPartitionDist m k) := by
    apply le_antisymm
    · rw [minimaxDetection_def]
      refine csSup_le ⟨_, ⟨nearlyBalancedPartitionDist m k, hnbPB, rfl⟩⟩ ?_
      rintro _ ⟨PB, hPB, rfl⟩
      exact worstCaseDetection_le_nearlyBalancedPartitionDist hm hk hlo hhi hPB
    · exact worstCaseDetection_le_minimaxDetection hlo' hnbPB
  refine ⟨hmax, ?_⟩
  rw [hmax, worstCaseDetection_eq_expectedCCDetection_adversarialDist hm hlo hhi hnbPB
      (isCoordPermInvariant_nearlyBalancedPartitionDist m k),
    expectedCCDetection_eq_sub_expectedPartitionL1Dev
      (isBoundedInfDist_adversarialDist hm hlo hhi).isProbDist hnbPB, Fintype.card_fin]

/-- When $k \mid m$, `balancedPartitionDist m k` maximizes `worstCaseDetection lam` over all
partition probability distributions $P_B$ on $\mathrm{Fin}\,m \to \mathrm{Fin}\,k$. -/
theorem worstCaseDetection_le_balancedPartitionDist {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hdvd : k ∣ m) {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1)
    {PB : (Fin m → Fin k) → ℝ} (hPB : IsProbDist PB) :
    worstCaseDetection lam PB ≤ worstCaseDetection lam (balancedPartitionDist m k) := by
  rw [← nearlyBalancedPartitionDist_eq_balancedPartitionDist hdvd]
  exact worstCaseDetection_le_nearlyBalancedPartitionDist hm hk hlo hhi hPB

/-- When $1 \le m$, $1 \le k$, $k \mid m$, and $m^{-1} \le \lambda \le 1$,
`balancedPartitionDist m k` achieves `minimaxDetection (Fin m) (Fin k) lam` and satisfies
$R_d^\star(\lambda) = 1 - \frac{1}{2k} - \frac{1}{4}\mathbb{E}_{P^\star}[g(Q^\star_\lambda, B)]$. -/
theorem minimaxDetection_eq_balancedPartitionDist {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hdvd : k ∣ m) {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1) :
    minimaxDetection (Fin m) (Fin k) lam =
      worstCaseDetection lam (balancedPartitionDist m k) ∧
      minimaxDetection (Fin m) (Fin k) lam =
        1 - 1 / (2 * (k : ℝ)) -
          (1 / 4 : ℝ) * expectedPartitionL1Dev (adversarialDist m lam)
            (balancedPartitionDist m k) := by
  rw [← nearlyBalancedPartitionDist_eq_balancedPartitionDist hdvd]
  exact minimaxDetection_eq_nearlyBalancedPartitionDist hm hk hlo hhi

end OptimalPartition

end Papers.arxiv_2505_08878
