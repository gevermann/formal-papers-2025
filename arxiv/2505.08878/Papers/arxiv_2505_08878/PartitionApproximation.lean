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

public import Papers.arxiv_2505_08878.PartitionOptimization

/-!
# Binomial Partition Approximation and Diaconis–Freedman Error Bounds

Formalizes i.i.d. uniform partition sampling (`iidUnifPartitionDist`), the exact binomial closed
form (`approxMinimaxDetection`) for worst-case correlated-channel detection under i.i.d. sampling,
prefix-marginal reductions to finite urn sampling, non-asymptotic $O(1 / m)$ Diaconis–Freedman
error bounds (both the sharper divisible bound when $k \mid m$ and the unconditional $2 k \lceil
1 / \lambda \rceil / m$ bound for all $1 \le m, k$), and concrete intended-domain joint
non-vacuity witnesses under standard Lean axioms.

## Main declarations and source correspondence (`arXiv:2505.08878v1`)

- §3.3 (`main_arxiv.tex` lines 646–671) & Appendix (`appendix.tex` lines 619–646):
  `iidUnifPartitionDist`, `isProbDist_iidUnifPartitionDist`,
  `isCoordPermInvariant_iidUnifPartitionDist`, `urnWithReplacementDist_balancedMultiplicity`,
  `iidUnifPartitionDist_eq_urnWithReplacementDist`,
  `iidUnifPartitionDist_eq_urnWithReplacementDist_ones`, `approxMinimaxDetection`,
  `expectedPartitionL1Dev_adversarialDist_iidUnif_eq`,
  `expectedCCDetection_adversarialDist_iidUnif_eq_approxMinimaxDetection`,
  `worstCaseDetection_iidUnif_eq_approxMinimaxDetection`,
  `approxMinimaxDetection_le_minimaxDetection`.
- §3.3 (`\label{thm:approx_maxmin_detection}`, `main_arxiv.tex` lines 664–675) & Appendix
  (`appendix.tex` lines 668–680): `approxMinimaxDetection_error_le_of_dvd`,
  `thm_approx_maxmin_detection`.
- Joint intended-domain non-vacuity: `nonvacuity_joint_intended_domain`,
  `nonvacuity_unconditional_nondivisible`.
-/

public section

namespace Papers.arxiv_2505_08878

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Finset Nat

section IIDUniformSampling
/-- Product uniform probability distribution $b \mapsto k^{-m}$ on $\mathrm{Fin}\,m \to
\mathrm{Fin}\,k$, corresponding to $m$ independent uniform draws over $\mathrm{Fin}\,k$. -/
noncomputable def iidUnifPartitionDist (m k : ℕ) : (Fin m → Fin k) → ℝ := fun _ ↦ ((k : ℝ)⁻¹) ^ m
lemma iidUnifPartitionDist_def (m k : ℕ) :
    iidUnifPartitionDist m k = fun _ : Fin m → Fin k ↦ ((k : ℝ)⁻¹) ^ m := by rfl
@[simp, grind =] lemma iidUnifPartitionDist_apply (m k : ℕ) (b : Fin m → Fin k) :
    iidUnifPartitionDist m k b = ((k : ℝ)⁻¹) ^ m := by rfl

/-- `iidUnifPartitionDist m k` coincides with the $m$-fold product `iidJointDist` of
`unifProbDist (Fin k)`. -/
lemma iidUnifPartitionDist_eq_iidJointDist (m k : ℕ) :
    iidUnifPartitionDist m k = iidJointDist m (unifProbDist (Fin k)) := by
  ext b; simp [iidUnifPartitionDist_apply, iidJointDist_apply, unifProbDist_apply]

/-- For $1 \le k$, `iidUnifPartitionDist m k` is a valid probability distribution on
$\mathrm{Fin}\,m \to \mathrm{Fin}\,k$. -/
theorem isProbDist_iidUnifPartitionDist {m k : ℕ} (hk : 1 ≤ k) :
    IsProbDist (iidUnifPartitionDist m k) := by
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [iidUnifPartitionDist_eq_iidJointDist]
  exact isProbDist_iidJointDist m isProbDist_unifProbDist

/-- `iidUnifPartitionDist m k` is invariant under all coordinate permutations
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,m)$. -/
theorem isCoordPermInvariant_iidUnifPartitionDist (m k : ℕ) :
    IsCoordPermInvariant (iidUnifPartitionDist m k) := by
  rw [isCoordPermInvariant_iff]; intro σ b; simp

/-- When $1 \le m$ and $k \mid m$, sampling $r$ draws with replacement from an urn with
`balancedMultiplicity m k` equals `iidUnifPartitionDist r k`. -/
theorem urnWithReplacementDist_balancedMultiplicity {m k : ℕ} (hm : 1 ≤ m) (hdvd : k ∣ m)
    (r : ℕ) : urnWithReplacementDist (balancedMultiplicity m k) r = iidUnifPartitionDist r k := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hdvd; omega
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (k : ℝ) * ((m / k : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
  have hdiv : ((m / k : ℕ) : ℝ) / (m : ℝ) = (k : ℝ)⁻¹ := by rw [← hmul]; field_simp [hm_ne, hk_ne]
  ext b
  rw [urnWithReplacementDist_apply, sum_balancedMultiplicity hdvd, iidUnifPartitionDist_apply]
  simp only [balancedMultiplicity_apply, hdiv, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- When $k \mid m$, `iidUnifPartitionDist m k` coincides with $m$-draw sampling with replacement
from `balancedMultiplicity m k`. -/
theorem iidUnifPartitionDist_eq_urnWithReplacementDist {m k : ℕ} (hdvd : k ∣ m) :
    iidUnifPartitionDist m k = urnWithReplacementDist (balancedMultiplicity m k) m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext b; simp [iidUnifPartitionDist_apply, urnWithReplacementDist_apply]
  · exact (urnWithReplacementDist_balancedMultiplicity hm hdvd m).symm

/-- `iidUnifPartitionDist m k` coincides with $m$-draw sampling with replacement from a $k$-color
urn with unit multiplicity per color. -/
theorem iidUnifPartitionDist_eq_urnWithReplacementDist_ones (m k : ℕ) :
    iidUnifPartitionDist m k = urnWithReplacementDist (fun _ : Fin k ↦ 1) m := by
  ext b; simp [iidUnifPartitionDist_apply, urnWithReplacementDist_apply, one_div]

private lemma sum_iidUnifPartitionDist_snoc {r k : ℕ} (F : (Fin (r + 1) → Fin k) → ℝ) :
    ∑ b : Fin (r + 1) → Fin k, iidUnifPartitionDist (r + 1) k b * F b =
      ∑ b' : Fin r → Fin k, iidUnifPartitionDist r k b' *
        ((k : ℝ)⁻¹ * ∑ x : Fin k, F (Fin.snoc (α := fun _ ↦ Fin k) b' x)) := by
  rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (r + 1) ↦ Fin k))
    (fun p ↦ iidUnifPartitionDist (r + 1) k (Fin.snoc p.2 p.1) * F (Fin.snoc p.2 p.1))
    (fun b ↦ iidUnifPartitionDist (r + 1) k b * F b) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  simp only [iidUnifPartitionDist_apply, pow_succ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_iidUnifPartitionDist_prefix {m k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ m)
    (F : (Fin r → Fin k) → ℝ) :
    ∑ b : Fin m → Fin k, iidUnifPartitionDist m k b * F (fun j : Fin r ↦ b (j.castLE hr)) =
      ∑ b₀ : Fin r → Fin k, iidUnifPartitionDist r k b₀ * F b₀ := by
  induction m with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; rfl
  | succ m ih =>
    rcases hr.eq_or_lt with rfl | hlt
    · rfl
    · have hr' : r ≤ m := Nat.lt_succ_iff.mp hlt
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [sum_iidUnifPartitionDist_snoc]
      have hstep (b' : Fin m → Fin k) :
          (k : ℝ)⁻¹ * ∑ x : Fin k,
              F (fun j : Fin r ↦ Fin.snoc (α := fun _ ↦ Fin k) b' x (j.castLE hr)) =
            F (fun j : Fin r ↦ b' (j.castLE hr')) := by
        have hcongr (x : Fin k) :
            (fun j : Fin r ↦ Fin.snoc (α := fun _ ↦ Fin k) b' x (j.castLE hr)) =
              fun j : Fin r ↦ b' (j.castLE hr') := funext fun j ↦ by
          rw [show j.castLE hr = (j.castLE hr').castSucc from Fin.ext (by simp),
            Fin.snoc_castSucc]
        simp_rw [hcongr]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hk_ne]
      simp_rw [hstep]; exact ih hr'
end IIDUniformSampling

section BinomialClosedForm
/-- Approximate max-min correlated-channel detection rate
$\tilde{R}_d^\star(\lambda) = 1 - \frac{1}{2k} - \frac{1}{4} \sum_{c=0}^t \Pr[Y = c]
\bigl(|(c - t)\lambda + (1 - k^{-1})| + (k - 1)|c\lambda - k^{-1}|\bigr)$ for $t = \lfloor
1 / \lambda \rfloor$ and $Y \sim \mathrm{Bin}(t, k^{-1})$. -/
noncomputable def approxMinimaxDetection (k : ℕ) (lam : ℝ) : ℝ :=
  let t := ⌊1 / lam⌋₊
  1 - 1 / (2 * (k : ℝ)) - (1 / 4 : ℝ) * ∑ c : Fin (t + 1), binomProbDist t (k : ℝ)⁻¹ c *
    (|((c.1 : ℝ) - (t : ℝ)) * lam + (1 - (k : ℝ)⁻¹)| +
      ((k : ℝ) - 1) * |(c.1 : ℝ) * lam - (k : ℝ)⁻¹|)
lemma approxMinimaxDetection_def (k : ℕ) (lam : ℝ) :
    approxMinimaxDetection k lam =
      let t := ⌊1 / lam⌋₊
      1 - 1 / (2 * (k : ℝ)) - (1 / 4 : ℝ) * ∑ c : Fin (t + 1), binomProbDist t (k : ℝ)⁻¹ c *
        (|((c.1 : ℝ) - (t : ℝ)) * lam + (1 - (k : ℝ)⁻¹)| +
          ((k : ℝ) - 1) * |(c.1 : ℝ) * lam - (k : ℝ)⁻¹|) := by rfl
@[simp, grind =] lemma approxMinimaxDetection_apply (k : ℕ) (lam : ℝ) :
    approxMinimaxDetection k lam = 1 - 1 / (2 * (k : ℝ)) -
      (1 / 4 : ℝ) * ∑ c : Fin (⌊1 / lam⌋₊ + 1), binomProbDist ⌊1 / lam⌋₊ (k : ℝ)⁻¹ c *
        (|((c.1 : ℝ) - (⌊1 / lam⌋₊ : ℝ)) * lam + (1 - (k : ℝ)⁻¹)| +
          ((k : ℝ) - 1) * |(c.1 : ℝ) * lam - (k : ℝ)⁻¹|) := by rfl

private lemma sum_binomProbDist_step (r : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    ∑ c : Fin (r + 1), binomProbDist r p c * (p * g (c.1 + 1) + (1 - p) * g c.1) =
      ∑ c : Fin (r + 2), binomProbDist (r + 1) p c * g c.1 := by
  let B (n c : ℕ) : ℝ := (n.choose c : ℝ) * p ^ c * (1 - p) ^ (n - c)
  change ∑ c : Fin (r + 1), B r c.1 * (p * g (c.1 + 1) + (1 - p) * g c.1) =
    ∑ c : Fin (r + 2), B (r + 1) c.1 * g c.1
  rw [Fin.sum_univ_eq_sum_range (fun c ↦ B r c * (p * g (c + 1) + (1 - p) * g c)),
    Fin.sum_univ_eq_sum_range (fun c ↦ B (r + 1) c * g c)]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun c ↦ B r c * ((1 - p) * g c)) r,
    Finset.sum_range_succ' (fun c ↦ B (r + 1) c * g c) (r + 1)]
  have htail : ∑ c ∈ Finset.range r, B r (c + 1) * ((1 - p) * g (c + 1)) =
      ∑ c ∈ Finset.range (r + 1), B r (c + 1) * ((1 - p) * g (c + 1)) := by
    rw [Finset.sum_range_succ (fun c ↦ B r (c + 1) * ((1 - p) * g (c + 1))) r]; simp [B]
  rw [htail, ← add_assoc, ← Finset.sum_add_distrib, show B r 0 * ((1 - p) * g 0) =
    B (r + 1) 0 * g 0 by simp only [B, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
      Nat.sub_zero, pow_succ]; ring]
  congr 1; refine Finset.sum_congr rfl fun c hc ↦ ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hc) with hlt | rfl
  · have hch : ((r + 1).choose (c + 1) : ℝ) = (r.choose c : ℝ) + (r.choose (c + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ r c
    simp only [B, Nat.succ_sub_succ, hch, pow_succ p]
    rw [show r - c = (r - (c + 1)) + 1 by omega, pow_succ (1 - p)]; ring
  · simp only [B, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, pow_succ p]; ring

private lemma sum_iidUnif_count_eq_binom {k : ℕ} (hk : 1 ≤ k) (r : ℕ) (s : Fin k) (g : ℕ → ℝ) :
    ∑ b : Fin r → Fin k, iidUnifPartitionDist r k b *
        g #(Finset.univ.filter fun i : Fin r ↦ b i = s) =
      ∑ c : Fin (r + 1), binomProbDist r (k : ℝ)⁻¹ c * g c.1 := by
  induction r generalizing g with
  | zero => rw [Fintype.sum_unique, Fin.sum_univ_one]; simp
  | succ r ih =>
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sum_iidUnifPartitionDist_snoc]
    have hcnt (b' : Fin r → Fin k) (x : Fin k) :
        #(Finset.univ.filter fun i : Fin (r + 1) ↦ Fin.snoc (α := fun _ ↦ Fin k) b' x i = s) =
          #(Finset.univ.filter fun i : Fin r ↦ b' i = s) + if x = s then 1 else 0 := by
      simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hstep (b' : Fin r → Fin k) :
        (k : ℝ)⁻¹ * ∑ x : Fin k, g #(Finset.univ.filter fun i : Fin (r + 1) ↦
            Fin.snoc (α := fun _ ↦ Fin k) b' x i = s) =
          (k : ℝ)⁻¹ * g (#(Finset.univ.filter fun i : Fin r ↦ b' i = s) + 1) +
            (1 - (k : ℝ)⁻¹) * g #(Finset.univ.filter fun i : Fin r ↦ b' i = s) := by
      set c₀ := #(Finset.univ.filter fun i : Fin r ↦ b' i = s)
      simp_rw [hcnt b']
      have herase : ∑ x ∈ Finset.univ.erase s, g (c₀ + if x = s then 1 else 0) =
          ∑ _ ∈ Finset.univ.erase s, g c₀ :=
        Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), herase, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one]
      simp only [↓reduceIte]; field_simp [hk_ne]; ring
    simp_rw [hstep]
    rw [ih (fun c ↦ (k : ℝ)⁻¹ * g (c + 1) + (1 - (k : ℝ)⁻¹) * g c), sum_binomProbDist_step]

private lemma sum_fin_eq_sum_prefix_of_zero {m r : ℕ} (hr : r ≤ m) {f : Fin m → ℝ}
    (hz : ∀ i : Fin m, r ≤ i.1 → f i = 0) :
    ∑ i : Fin m, f i = ∑ j : Fin r, f (j.castLE hr) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hr))),
    Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hr h]
  exact fun i _ hi ↦ hz i (le_of_not_gt fun hlt ↦
    hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩))

private lemma partitionDist_eq_prefix_of_zero {m r : ℕ} {S : Type*} (hr : r ≤ m)
    {q : Fin m → ℝ} (hz : ∀ i : Fin m, r ≤ i.1 → q i = 0) (b : Fin m → S) (s : S) :
    partitionDist q b s =
      partitionDist (fun j : Fin r ↦ q (j.castLE hr)) (fun j : Fin r ↦ b (j.castLE hr)) s := by
  rw [partitionDist_apply, partitionDist_apply,
    sum_fin_eq_sum_prefix_of_zero hr fun i hi ↦ by by_cases hb : b i = s <;> simp [hb, hz i hi]]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hb : b (j.castLE hr) = s <;> simp [hb]

private lemma partitionL1Dev_eq_prefix_of_zero {m r : ℕ} {S : Type*} [Fintype S] (hr : r ≤ m)
    {q : Fin m → ℝ} (hz : ∀ i : Fin m, r ≤ i.1 → q i = 0) (b : Fin m → S) :
    partitionL1Dev q b =
      partitionL1Dev (fun j : Fin r ↦ q (j.castLE hr)) (fun j : Fin r ↦ b (j.castLE hr)) := by
  rw [partitionL1Dev_apply, partitionL1Dev_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [partitionDist_eq_prefix_of_zero hr hz b s]

private lemma isProbDist_prefix_of_zero {m r : ℕ} (hr : r ≤ m) {q : Fin m → ℝ}
    (hq : IsProbDist q) (hz : ∀ i : Fin m, r ≤ i.1 → q i = 0) :
    IsProbDist (fun j : Fin r ↦ q (j.castLE hr)) :=
  isProbDist_iff.mpr ⟨fun j ↦ hq.nonneg (j.castLE hr), by
    rw [← sum_fin_eq_sum_prefix_of_zero hr hz, hq.sum_eq_one]⟩

/-- Exact binomial closed form for the expected partition $\ell^1$ deviation
$\mathbb{E}_{B \sim \mathrm{Unif}(\mathrm{Fin}\,k)^m}[g(Q^\star_\lambda, B)]$ at the adversarial
vertex distribution `adversarialDist m lam`. -/
theorem expectedPartitionL1Dev_adversarialDist_iidUnif_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1) :
    expectedPartitionL1Dev (adversarialDist m lam) (iidUnifPartitionDist m k) =
      let t := ⌊1 / lam⌋₊
      ∑ c : Fin (t + 1), binomProbDist t (k : ℝ)⁻¹ c *
        (|((c.1 : ℝ) - (t : ℝ)) * lam + (1 - (k : ℝ)⁻¹)| +
          ((k : ℝ) - 1) * |(c.1 : ℝ) * lam - (k : ℝ)⁻¹|) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos : 0 < lam := lt_of_lt_of_le (inv_pos.mpr hm_pos) hlo
  set t := ⌊1 / lam⌋₊
  have ht_le : (t : ℝ) ≤ 1 / lam := Nat.floor_le (zero_le_one.trans ((one_le_div hpos).mpr hhi))
  have hdiv_m : 1 / lam ≤ (m : ℝ) := (div_le_iff₀ hpos).mpr <|
    (mul_inv_cancel₀ hm_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hlo hm_pos.le)
  have htm : t ≤ m := Nat.cast_le.mp (ht_le.trans hdiv_m)
  rcases htm.eq_or_lt with hteq | ht_lt_m
  · have hmlam : (t : ℝ) * lam = 1 :=
      le_antisymm ((le_div_iff₀ hpos).mp ht_le) (hteq ▸ (div_le_iff₀ hpos).mp hdiv_m)
    have hq_const (i : Fin m) : adversarialDist m lam i = lam := by
      rw [adversarialDist_apply, ite_eq_left_iff.mpr (absurd (hteq.symm ▸ i.2))]
    have hp_eq (b : Fin m → Fin k) (s : Fin k) :
        partitionDist (adversarialDist m lam) b s =
          (#(Finset.univ.filter fun i : Fin m ↦ b i = s) : ℝ) * lam := by
      rw [partitionDist_eq_sum_filter]; simp_rw [hq_const]; rw [Finset.sum_const, nsmul_eq_mul]
    rw [expectedPartitionL1Dev_apply]; simp_rw [partitionL1Dev_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcolor (s : Fin k) :
        ∑ b : Fin m → Fin k, iidUnifPartitionDist m k b *
            |partitionDist (adversarialDist m lam) b s - unifProbDist (Fin k) s| =
          ∑ c : Fin (m + 1), binomProbDist m (k : ℝ)⁻¹ c * |(c.1 : ℝ) * lam - (k : ℝ)⁻¹| := by
      simp_rw [hp_eq _ s, unifProbDist_apply, Fintype.card_fin]
      exact sum_iidUnif_count_eq_binom hk m s fun c ↦ |(c : ℝ) * lam - (k : ℝ)⁻¹|
    simp_rw [hcolor]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    subst hteq; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [show ((c.1 : ℝ) - (t : ℝ)) * lam + (1 - (k : ℝ)⁻¹) = (c.1 : ℝ) * lam - (k : ℝ)⁻¹ by
      linear_combination -hmlam]; ring
  · have hr : t + 1 ≤ m := ht_lt_m
    have hceil_t : ⌈1 / lam⌉₊ ≤ t + 1 :=
      Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)
    have hz : ∀ i : Fin m, t + 1 ≤ i.1 → adversarialDist m lam i = 0 := fun _ hi ↦
      adversarialDist_eq_zero_of_ceil_le hpos (hceil_t.trans hi)
    rw [expectedPartitionL1Dev_apply]; simp_rw [partitionL1Dev_eq_prefix_of_zero hr hz]
    rw [sum_iidUnifPartitionDist_prefix hk hr]; simp_rw [partitionL1Dev_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hp_snoc (b' : Fin t → Fin k) (x s : Fin k) :
        partitionDist (fun j : Fin (t + 1) ↦ adversarialDist m lam (j.castLE hr))
            (Fin.snoc (α := fun _ ↦ Fin k) b' x) s =
          (#(Finset.univ.filter fun j : Fin t ↦ b' j = s) : ℝ) * lam +
            if x = s then 1 - (t : ℝ) * lam else 0 := by
      rw [partitionDist_apply, Fin.sum_univ_castSucc]
      have hinit : ∑ j : Fin t,
            {u : Fin (t + 1) | Fin.snoc (α := fun _ ↦ Fin k) b' x u = s}.indicator
              (fun u ↦ adversarialDist m lam (u.castLE hr)) j.castSucc =
          (#(Finset.univ.filter fun j : Fin t ↦ b' j = s) : ℝ) * lam := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hjlt : (j.castSucc.castLE hr).1 < ⌊1 / lam⌋₊ := j.2
        have hqj : adversarialDist m lam (j.castSucc.castLE hr) = lam := by
          rw [adversarialDist_apply, ite_eq_left_iff.mpr (absurd hjlt)]
        by_cases hbj : b' j = s
        · rw [Set.indicator_of_mem (by simpa using hbj), hqj]; simp [hbj]
        · rw [Set.indicator_of_notMem (by simpa using hbj)]; simp [hbj]
      have hlast : {u : Fin (t + 1) | Fin.snoc (α := fun _ ↦ Fin k) b' x u = s}.indicator
            (fun u ↦ adversarialDist m lam (u.castLE hr)) (Fin.last t) =
          if x = s then 1 - (t : ℝ) * lam else 0 := by
        have hql : adversarialDist m lam ((Fin.last t).castLE hr) = 1 - (t : ℝ) * lam := by
          rw [adversarialDist_apply, show ((Fin.last t).castLE hr).1 = ⌊1 / lam⌋₊ from rfl,
            ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _), ite_eq_left_iff.mpr (absurd rfl)]
        by_cases hxs : x = s
        · rw [Set.indicator_of_mem (by simpa using hxs), hql, ite_eq_left_iff.mpr (absurd hxs)]
        · rw [Set.indicator_of_notMem (by simpa using hxs),
            ite_eq_right_iff.mpr fun h ↦ absurd h hxs]
      rw [hinit, hlast]
    have hcolor (s : Fin k) :
        ∑ b₀ : Fin (t + 1) → Fin k, iidUnifPartitionDist (t + 1) k b₀ *
            |partitionDist (fun j : Fin (t + 1) ↦ adversarialDist m lam (j.castLE hr)) b₀ s -
              unifProbDist (Fin k) s| =
          (k : ℝ)⁻¹ * ∑ c : Fin (t + 1), binomProbDist t (k : ℝ)⁻¹ c *
            (|((c.1 : ℝ) - (t : ℝ)) * lam + (1 - (k : ℝ)⁻¹)| +
              ((k : ℝ) - 1) * |(c.1 : ℝ) * lam - (k : ℝ)⁻¹|) := by
      rw [sum_iidUnifPartitionDist_snoc]
      have hstep (b' : Fin t → Fin k) :
          (k : ℝ)⁻¹ * ∑ x : Fin k,
              |partitionDist (fun j : Fin (t + 1) ↦ adversarialDist m lam (j.castLE hr))
                (Fin.snoc (α := fun _ ↦ Fin k) b' x) s - unifProbDist (Fin k) s| =
            (k : ℝ)⁻¹ *
              (|((#(Finset.univ.filter fun j : Fin t ↦ b' j = s) : ℝ) - (t : ℝ)) * lam +
                  (1 - (k : ℝ)⁻¹)| +
                ((k : ℝ) - 1) *
                  |(#(Finset.univ.filter fun j : Fin t ↦ b' j = s) : ℝ) * lam - (k : ℝ)⁻¹|) := by
        set c₀ := #(Finset.univ.filter fun j : Fin t ↦ b' j = s)
        simp_rw [hp_snoc b' _ s, unifProbDist_apply, Fintype.card_fin]; congr 1
        have herase : ∑ x ∈ Finset.univ.erase s,
              |(c₀ : ℝ) * lam + (if x = s then 1 - (t : ℝ) * lam else 0) - (k : ℝ)⁻¹| =
            ∑ _ ∈ Finset.univ.erase s, |(c₀ : ℝ) * lam - (k : ℝ)⁻¹| :=
          Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), herase, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one]
        simp only [↓reduceIte]; congr 1; congr 1; ring
      simp_rw [hstep, ← mul_assoc, mul_comm (iidUnifPartitionDist t k _) ((k : ℝ)⁻¹), mul_assoc,
        ← Finset.mul_sum]
      congr 1; exact sum_iidUnif_count_eq_binom hk t s fun c ↦
        |((c : ℝ) - (t : ℝ)) * lam + (1 - (k : ℝ)⁻¹)| +
          ((k : ℝ) - 1) * |(c : ℝ) * lam - (k : ℝ)⁻¹|
    simp_rw [hcolor]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hk_ne, one_mul]

/-- Expected correlated-channel detection probability at `adversarialDist m lam` under
`iidUnifPartitionDist m k` equals `approxMinimaxDetection k lam`. -/
theorem expectedCCDetection_adversarialDist_iidUnif_eq_approxMinimaxDetection {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1) :
    expectedCCDetection (adversarialDist m lam) (iidUnifPartitionDist m k) =
      approxMinimaxDetection k lam := by
  have hneS : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [expectedCCDetection_eq_sub_expectedPartitionL1Dev
      (isBoundedInfDist_adversarialDist hm hlo hhi).isProbDist
      (isProbDist_iidUnifPartitionDist hk),
    expectedPartitionL1Dev_adversarialDist_iidUnif_eq hm hk hlo hhi,
    approxMinimaxDetection_apply, Fintype.card_fin]

/-- Worst-case correlated-channel detection probability of `iidUnifPartitionDist m k` over
$\|Q_X\|_\infty \le \lambda$ equals `approxMinimaxDetection k lam`. -/
theorem worstCaseDetection_iidUnif_eq_approxMinimaxDetection {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1) :
    worstCaseDetection lam (iidUnifPartitionDist m k) = approxMinimaxDetection k lam := by
  have hneS : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [worstCaseDetection_eq_expectedCCDetection_adversarialDist hm hlo hhi
      (isProbDist_iidUnifPartitionDist hk) (isCoordPermInvariant_iidUnifPartitionDist m k),
    expectedCCDetection_adversarialDist_iidUnif_eq_approxMinimaxDetection hm hk hlo hhi]

/-- Because `iidUnifPartitionDist m k` is a valid partition distribution on $\mathrm{Fin}\,m \to
\mathrm{Fin}\,k$, `approxMinimaxDetection k lam` is always a lower bound on
`minimaxDetection (Fin m) (Fin k) lam`. -/
theorem approxMinimaxDetection_le_minimaxDetection {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1) :
    approxMinimaxDetection k lam ≤ minimaxDetection (Fin m) (Fin k) lam := by
  have hneX : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hneS : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hlo' : (Fintype.card (Fin m) : ℝ)⁻¹ ≤ lam := by simpa using hlo
  rw [← worstCaseDetection_iidUnif_eq_approxMinimaxDetection hm hk hlo hhi]
  exact worstCaseDetection_le_minimaxDetection hlo' (isProbDist_iidUnifPartitionDist hk)
end BinomialClosedForm

section ApproximationErrorBounds
private lemma ceil_inv_le_of_inv_le {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam) :
    ⌈1 / lam⌉₊ ≤ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpos : 0 < lam := lt_of_lt_of_le (inv_pos.mpr hm_pos) hlo
  exact Nat.ceil_le.mpr ((div_le_iff₀ hpos).mpr <|
    (mul_inv_cancel₀ hm_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hlo hm_pos.le))

private lemma sum_permClassDist_prefix {m k r : ℕ} {n : Fin k → ℕ} (hn : ∑ s, n s = m)
    (hr : r ≤ m) (F : (Fin r → Fin k) → ℝ) :
    ∑ b : Fin m → Fin k, permClassDist n b * F (fun j : Fin r ↦ b (j.castLE hr)) =
      ∑ b₀ : Fin r → Fin k, urnWithoutReplacementDist n r b₀ * F b₀ := by
  simp_rw [permClassDist_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.sum_fiberwise_of_maps_to
      (g := fun b : Fin m → Fin k ↦ fun j : Fin r ↦ b (j.castLE hr))
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
  rw [Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2],
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv,
    urnWithoutReplacementDist_eq_sum_permClass n hn hr b₀]

private lemma expectedPartitionL1Dev_adversarialDist_permClassDist_eq_urn {m k r : ℕ}
    (hm : 1 ≤ m) {n : Fin k → ℕ} (hn : ∑ s, n s = m) {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam)
    (hr_ceil : ⌈1 / lam⌉₊ ≤ r) (hr : r ≤ m) :
    expectedPartitionL1Dev (adversarialDist m lam) (permClassDist n) =
      expectedPartitionL1Dev (fun j : Fin r ↦ adversarialDist m lam (j.castLE hr))
        (urnWithoutReplacementDist n r) := by
  have hpos : 0 < lam := lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlo
  have hz : ∀ i : Fin m, r ≤ i.1 → adversarialDist m lam i = 0 :=
    fun _ hi ↦ adversarialDist_eq_zero_of_ceil_le hpos (hr_ceil.trans hi)
  rw [expectedPartitionL1Dev_apply, expectedPartitionL1Dev_apply]
  simp_rw [partitionL1Dev_eq_prefix_of_zero hr hz]
  exact sum_permClassDist_prefix hn hr _

private lemma quarter_abs_expectedPartitionL1Dev_sub_le_finTvDist {r k : ℕ} (hk : 1 ≤ k)
    {q : Fin r → ℝ} (hq : IsProbDist q) (P Q : (Fin r → Fin k) → ℝ) :
    (1 / 4 : ℝ) * |expectedPartitionL1Dev q P - expectedPartitionL1Dev q Q| ≤ finTvDist P Q := by
  have hneS : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [expectedPartitionL1Dev_apply, expectedPartitionL1Dev_apply, ← Finset.sum_sub_distrib,
    finTvDist_apply]; simp_rw [← sub_mul]
  calc
    (1 / 4 : ℝ) * |∑ b : Fin r → Fin k, (P b - Q b) * partitionL1Dev q b|
      ≤ (1 / 4 : ℝ) * ∑ b : Fin r → Fin k, |(P b - Q b) * partitionL1Dev q b| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 4 : ℝ) * ∑ b : Fin r → Fin k, |P b - Q b| * 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ ?_) (by norm_num)
        obtain ⟨h0, h2⟩ := partitionL1Dev_le_two hq b
        rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = (1 / 2 : ℝ) * ∑ b : Fin r → Fin k, |P b - Q b| := by rw [← Finset.sum_mul]; ring

private lemma approxMinimaxDetection_error_le_finTvDist_urn {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1) :
    |approxMinimaxDetection k lam - minimaxDetection (Fin m) (Fin k) lam| ≤
      finTvDist (urnWithoutReplacementDist (nearlyBalancedMultiplicity m k) ⌈1 / lam⌉₊)
        (iidUnifPartitionDist ⌈1 / lam⌉₊ k) := by
  have hneS : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set r := ⌈1 / lam⌉₊; set n := nearlyBalancedMultiplicity m k
  have hr : r ≤ m := ceil_inv_le_of_inv_le hm hlo
  have hpos : 0 < lam := lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlo
  have hz : ∀ i : Fin m, r ≤ i.1 → adversarialDist m lam i = 0 :=
    fun _ hi ↦ adversarialDist_eq_zero_of_ceil_le hpos hi
  set q₀ : Fin r → ℝ := fun j ↦ adversarialDist m lam (j.castLE hr)
  have hq₀ : IsProbDist q₀ :=
    isProbDist_prefix_of_zero hr (isBoundedInfDist_adversarialDist hm hlo hhi).isProbDist hz
  have hmin := (minimaxDetection_eq_nearlyBalancedPartitionDist hm hk hlo hhi).2
  have happ : approxMinimaxDetection k lam = 1 - 1 / (2 * (k : ℝ)) -
      (1 / 4 : ℝ) * expectedPartitionL1Dev (adversarialDist m lam)
        (iidUnifPartitionDist m k) := by
    rw [← expectedCCDetection_adversarialDist_iidUnif_eq_approxMinimaxDetection hm hk hlo hhi,
      expectedCCDetection_eq_sub_expectedPartitionL1Dev
        (isBoundedInfDist_adversarialDist hm hlo hhi).isProbDist
        (isProbDist_iidUnifPartitionDist hk), Fintype.card_fin]
  have hiid_pref : expectedPartitionL1Dev (adversarialDist m lam) (iidUnifPartitionDist m k) =
      expectedPartitionL1Dev q₀ (iidUnifPartitionDist r k) := by
    rw [expectedPartitionL1Dev_apply, expectedPartitionL1Dev_apply]
    simp_rw [partitionL1Dev_eq_prefix_of_zero hr hz]
    exact sum_iidUnifPartitionDist_prefix hk hr _
  have hnb_pref : expectedPartitionL1Dev (adversarialDist m lam)
        (nearlyBalancedPartitionDist m k) =
      expectedPartitionL1Dev q₀ (urnWithoutReplacementDist n r) := by
    rw [nearlyBalancedPartitionDist_def]
    exact expectedPartitionL1Dev_adversarialDist_permClassDist_eq_urn hm
      (sum_nearlyBalancedMultiplicity m hk) hlo le_rfl hr
  rw [happ, hmin, hiid_pref, hnb_pref]
  refine (le_of_eq ?_).trans (quarter_abs_expectedPartitionL1Dev_sub_le_finTvDist hk hq₀ _ _)
  rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), ← abs_mul]; congr 1; ring

private lemma finTvDist_iidJointDist_le {α : Type*} [Fintype α] (r : ℕ) {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    finTvDist (iidJointDist r p) (iidJointDist r q) ≤ (r : ℝ) * finTvDist p q := by
  induction r with
  | zero =>
    rw [show iidJointDist 0 p = iidJointDist 0 q by ext _; simp [iidJointDist_apply],
      finTvDist_self]; simp
  | succ r ih =>
    have hprob_p := isProbDist_iidJointDist r hp
    rw [finTvDist_apply, ← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (r + 1) ↦ α))
      (fun u ↦ |iidJointDist (r + 1) p (Fin.snoc u.2 u.1) -
        iidJointDist (r + 1) q (Fin.snoc u.2 u.1)|)
      (fun b ↦ |iidJointDist (r + 1) p b - iidJointDist (r + 1) q b|) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have hsnoc (x : α) (b : Fin r → α) (w : α → ℝ) :
        iidJointDist (r + 1) w (Fin.snoc (α := fun _ ↦ α) b x) = iidJointDist r w b * w x := by
      simp [iidJointDist_apply, Fin.prod_univ_castSucc]
    have hpt (x : α) (b : Fin r → α) :
        |iidJointDist (r + 1) p (Fin.snoc (α := fun _ ↦ α) b x) -
            iidJointDist (r + 1) q (Fin.snoc (α := fun _ ↦ α) b x)| ≤
          iidJointDist r p b * |p x - q x| + |iidJointDist r p b - iidJointDist r q b| * q x := by
      rw [hsnoc x b p, hsnoc x b q]
      have htri := abs_sub_le (iidJointDist r p b * p x) (iidJointDist r p b * q x)
        (iidJointDist r q b * q x)
      rwa [← mul_sub, ← sub_mul, abs_mul, abs_of_nonneg (hprob_p.nonneg b), abs_mul,
        abs_of_nonneg (hq.nonneg x)] at htri
    have hsum_le : ∑ x : α, ∑ b : Fin r → α,
          |iidJointDist (r + 1) p (Fin.snoc (α := fun _ ↦ α) b x) -
            iidJointDist (r + 1) q (Fin.snoc (α := fun _ ↦ α) b x)| ≤
        2 * finTvDist p q + 2 * finTvDist (iidJointDist r p) (iidJointDist r q) := by
      refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun b _ ↦ hpt x b).trans_eq ?_
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hprob_p.sum_eq_one, hq.sum_eq_one, one_mul, mul_one, finTvDist_apply, finTvDist_apply]
      ring
    have hhalf := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    push_cast; linarith

private lemma finTvDist_nearlyBalanced_unif_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    finTvDist (fun s : Fin k ↦ (nearlyBalancedMultiplicity m k s : ℝ) / (m : ℝ))
      (unifProbDist (Fin k)) ≤ (k : ℝ) / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmk_pos : (0 : ℝ) < (m : ℝ) * (k : ℝ) := mul_pos hm_pos hk_pos
  have hpt (s : Fin k) :
      |(nearlyBalancedMultiplicity m k s : ℝ) / (m : ℝ) - unifProbDist (Fin k) s| ≤
        1 / (m : ℝ) := by
    rw [unifProbDist_apply, Fintype.card_fin]
    obtain ⟨hlo_s, hhi_s⟩ := nearlyBalancedMultiplicity_bounds (m := m) s
    have := Nat.div_add_mod m k; have := Nat.mod_lt m hk
    have hkn_ge : m ≤ k * nearlyBalancedMultiplicity m k s + k := by
      have := Nat.mul_le_mul_left k hlo_s; omega
    have hkn_le : k * nearlyBalancedMultiplicity m k s ≤ m + k := by
      have := Nat.mul_le_mul_left k hhi_s; have := Nat.mul_add_one k (m / k); omega
    have hgeR : (m : ℝ) ≤ (k : ℝ) * (nearlyBalancedMultiplicity m k s : ℝ) + (k : ℝ) := by
      exact_mod_cast hkn_ge
    have hleR : (k : ℝ) * (nearlyBalancedMultiplicity m k s : ℝ) ≤ (m : ℝ) + (k : ℝ) := by
      exact_mod_cast hkn_le
    have habs : |(k : ℝ) * (nearlyBalancedMultiplicity m k s : ℝ) - (m : ℝ)| ≤ (k : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show (nearlyBalancedMultiplicity m k s : ℝ) / (m : ℝ) - (k : ℝ)⁻¹ =
        ((k : ℝ) * (nearlyBalancedMultiplicity m k s : ℝ) - (m : ℝ)) / ((m : ℝ) * (k : ℝ)) by
      field_simp [hm_pos.ne', hk_pos.ne'], abs_div, abs_of_pos hmk_pos]
    exact (div_le_div_of_nonneg_right habs hmk_pos.le).trans_eq
      (by field_simp [hm_pos.ne', hk_pos.ne'])
  rw [finTvDist_apply]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hpt s) (by norm_num)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Sharper divisible Diaconis–Freedman approximation error bound: when $k \mid m$,
`approxMinimaxDetection k lam` approximates `minimaxDetection (Fin m) (Fin k) lam` within
$(k - 1) \lceil 1 / \lambda \rceil / m$. -/
theorem approxMinimaxDetection_error_le_of_dvd {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hdvd : k ∣ m) {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1) :
    |approxMinimaxDetection k lam - minimaxDetection (Fin m) (Fin k) lam| ≤
      ((k - 1 : ℕ) : ℝ) * (⌈1 / lam⌉₊ : ℝ) / (m : ℝ) := by
  have hsum_n := sum_balancedMultiplicity hdvd
  have hr : ⌈1 / lam⌉₊ ≤ m := ceil_inv_le_of_inv_le hm hlo
  refine (approxMinimaxDetection_error_le_finTvDist_urn hm hk hlo hhi).trans ?_
  rw [nearlyBalancedMultiplicity_eq_balancedMultiplicity hdvd,
    ← urnWithReplacementDist_balancedMultiplicity hm hdvd]
  have hdf := finTvDist_urnWithoutReplacementDist_le (balancedMultiplicity m k) hk
    (hsum_n.symm ▸ hm) (hsum_n.symm ▸ hr)
  rwa [hsum_n] at hdf

/-- Unconditional non-asymptotic approximation bound for max-min correlated-channel detection:
for all $1 \le m$, $1 \le k$, and $m^{-1} \le \lambda \le 1$,
$|\tilde{R}_d^\star(\lambda) - R_d^\star(\lambda)| \le 2 k \lceil 1 / \lambda \rceil / m$. -/
theorem thm_approx_maxmin_detection {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1) :
    |approxMinimaxDetection k lam - minimaxDetection (Fin m) (Fin k) lam| ≤
      2 * (k : ℝ) * (⌈1 / lam⌉₊ : ℝ) / (m : ℝ) := by
  have hneS : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set r := ⌈1 / lam⌉₊; set n := nearlyBalancedMultiplicity m k
  have hr : r ≤ m := ceil_inv_le_of_inv_le hm hlo
  have hsum_n : ∑ s, n s = m := sum_nearlyBalancedMultiplicity m hk
  refine ((approxMinimaxDetection_error_le_finTvDist_urn hm hk hlo hhi).trans
    (finTvDist_triangle (urnWithoutReplacementDist n r) (urnWithReplacementDist n r)
      (iidUnifPartitionDist r k))).trans ?_
  have hdf : finTvDist (urnWithoutReplacementDist n r) (urnWithReplacementDist n r) ≤
      ((k - 1 : ℕ) : ℝ) * (r : ℝ) / (m : ℝ) := by
    have h0 := finTvDist_urnWithoutReplacementDist_le n hk (hsum_n.symm ▸ hm) (hsum_n.symm ▸ hr)
    rwa [hsum_n] at h0
  let p : Fin k → ℝ := fun s ↦ (n s : ℝ) / (m : ℝ)
  have hurn_iid : urnWithReplacementDist n r = iidJointDist r p := by
    ext b; simp [urnWithReplacementDist_apply, iidJointDist_apply, hsum_n, p]
  have hp_prob : IsProbDist p := isProbDist_iff.mpr ⟨fun s ↦ by dsimp [p]; positivity, by
    dsimp only [p]
    rw [← Finset.sum_div, ← Nat.cast_sum, hsum_n, div_self (Nat.cast_ne_zero.mpr (by omega))]⟩
  have hprod : finTvDist (urnWithReplacementDist n r) (iidUnifPartitionDist r k) ≤
      (k : ℝ) * (r : ℝ) / (2 * (m : ℝ)) := by
    rw [hurn_iid, iidUnifPartitionDist_eq_iidJointDist]
    exact ((finTvDist_iidJointDist_le r hp_prob isProbDist_unifProbDist).trans
      (mul_le_mul_of_nonneg_left (finTvDist_nearlyBalanced_unif_le hm hk)
        (Nat.cast_nonneg r))).trans_eq (by ring)
  have h1 : ((k - 1 : ℕ) : ℝ) * (r : ℝ) / (m : ℝ) ≤ (k : ℝ) * (r : ℝ) / (m : ℝ) := by
    gcongr; exact_mod_cast Nat.sub_le k 1
  have h2 : (k : ℝ) * (r : ℝ) / (2 * (m : ℝ)) ≤ (k : ℝ) * (r : ℝ) / (m : ℝ) := by
    rw [show (k : ℝ) * (r : ℝ) / (2 * (m : ℝ)) = ((k : ℝ) * (r : ℝ) / (m : ℝ)) / 2 by ring]
    exact half_le_self (by positivity)
  linarith [show (k : ℝ) * (r : ℝ) / (m : ℝ) + (k : ℝ) * (r : ℝ) / (m : ℝ) =
    2 * (k : ℝ) * (r : ℝ) / (m : ℝ) by ring]
end ApproximationErrorBounds

section NonVacuity
/-- Concrete non-degenerate intended-domain verification on $m = 6$, $k = 2$, $\lambda = 2 / 5$:
simultaneously verifies feasibility of `adversarialDist 6 (2 / 5)`, validity of
`balancedPartitionDist 6 2`, zero perception (`optPerceptionProb = 1 / 2`) for every correlated
channel watermark kernel, exact values `approxMinimaxDetection 2 (2 / 5) = 5 / 8` and
`minimaxDetection (Fin 6) (Fin 2) (2 / 5) = 13 / 20` strictly exceeding random guessing $1 / 2$,
strict separation $\tilde{R}_d^\star < R_d^\star$, and the divisible error bound. -/
theorem nonvacuity_joint_intended_domain :
    IsBoundedInfDist (2 / 5) (adversarialDist 6 (2 / 5)) ∧
    IsProbDist (balancedPartitionDist 6 2) ∧
    (∀ b : Fin 6 → Fin 2,
      optPerceptionProb (unifProbDist (Fin 2)) (adversarialDist 6 (2 / 5))
        (ccWatermarkKernel (adversarialDist 6 (2 / 5)) b) = 1 / 2) ∧
    approxMinimaxDetection 2 (2 / 5) = 5 / 8 ∧
    minimaxDetection (Fin 6) (Fin 2) (2 / 5) = 13 / 20 ∧
    (1 / 2 < approxMinimaxDetection 2 (2 / 5) ∧
      approxMinimaxDetection 2 (2 / 5) < minimaxDetection (Fin 6) (Fin 2) (2 / 5)) ∧
    |approxMinimaxDetection 2 (2 / 5) - minimaxDetection (Fin 6) (Fin 2) (2 / 5)| ≤
      ((2 - 1 : ℕ) : ℝ) * (⌈1 / (2 / 5 : ℝ)⌉₊ : ℝ) / 6 := by
  obtain ⟨hm, hk, hdvd⟩ : 1 ≤ 6 ∧ 1 ≤ 2 ∧ 2 ∣ 6 := by decide
  obtain ⟨hlo, hhi⟩ : (6 : ℝ)⁻¹ ≤ 2 / 5 ∧ (2 / 5 : ℝ) ≤ 1 := by norm_num
  have hfloor : ⌊1 / (2 / 5 : ℝ)⌋₊ = 2 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hceil : ⌈1 / (2 / 5 : ℝ)⌉₊ = 3 := by rw [Nat.ceil_eq_iff (by decide)]; norm_num
  have happ : approxMinimaxDetection 2 (2 / 5) = 5 / 8 := by
    rw [approxMinimaxDetection_apply, hfloor, Fin.sum_univ_three]
    simp only [binomProbDist_apply, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num [Nat.choose]
  have hmin : minimaxDetection (Fin 6) (Fin 2) (2 / 5) = 13 / 20 := by
    have hr3_le : 3 ≤ 6 := by decide
    rw [(minimaxDetection_eq_balancedPartitionDist hm hk hdvd hlo hhi).2,
      balancedPartitionDist_def,
      expectedPartitionL1Dev_adversarialDist_permClassDist_eq_urn hm
        (sum_balancedMultiplicity hdvd) hlo hceil.le hr3_le, expectedPartitionL1Dev_apply]
    set q₀ : Fin 3 → ℝ := fun j ↦ adversarialDist 6 (2 / 5) (j.castLE hr3_le)
    let e3 : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
      { toFun := fun p i ↦ if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
        invFun := fun b ↦ (b 0, b 1, b 2)
        left_inv := fun ⟨a, b, c⟩ ↦ by simp
        right_inv := fun b ↦ by ext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e3]; simp_rw [Fintype.sum_prod_type]
    have hq₀_vals : q₀ 0 = 2 / 5 ∧ q₀ 1 = 2 / 5 ∧ q₀ 2 = 1 / 5 := by
      refine ⟨?_, ?_, ?_⟩ <;> (dsimp [q₀]; rw [adversarialDist_apply, hfloor]; norm_num)
    have hf (a b c s : Fin 2) : #(Finset.univ.filter (fun i : Fin 3 ↦ e3 (a, b, c) i = s)) =
        (if a = s then 1 else 0) + (if b = s then 1 else 0) + (if c = s then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp [e3, add_assoc]
    have hp (a b c s : Fin 2) : partitionDist q₀ (e3 (a, b, c)) s =
        (if a = s then (2 / 5 : ℝ) else 0) + (if b = s then (2 / 5 : ℝ) else 0) +
          (if c = s then (1 / 5 : ℝ) else 0) := by
      obtain ⟨hq0, hq1, hq2⟩ := hq₀_vals
      rw [partitionDist_apply, Fin.sum_univ_three]; simp [Set.indicator_apply, e3, hq0, hq1, hq2]
    simp only [urnWithoutReplacementDist_apply, balancedMultiplicity_apply, Fin.sum_univ_two,
      Fin.prod_univ_two, partitionL1Dev_apply, unifProbDist_apply, Fintype.card_fin, hf, hp]
    norm_num [Nat.descFactorial]
  have hadv := isBoundedInfDist_adversarialDist hm hlo hhi
  refine ⟨hadv, isProbDist_balancedPartitionDist hdvd,
    fun b ↦ optPerceptionProb_ccWatermarkKernel hadv.isProbDist b, happ, hmin,
    by rw [happ, hmin]; norm_num, approxMinimaxDetection_error_le_of_dvd hm hk hdvd hlo hhi⟩

/-- Non-divisible unconditional verification on $m = 21$, $k = 2$, $\lambda = 3 / 5$ ($2 \nmid
21$): verifies that `thm_approx_maxmin_detection` applies without $k \mid m$ and yields a
non-trivial error bound $8 / 21 < 1 / 2$ alongside $\tilde{R}_d^\star(3 / 5) = 3 / 5 > 1 / 2$. -/
theorem nonvacuity_unconditional_nondivisible :
    ¬ (2 ∣ 21) ∧
    IsBoundedInfDist (3 / 5) (adversarialDist 21 (3 / 5)) ∧
    IsProbDist (nearlyBalancedPartitionDist 21 2) ∧
    approxMinimaxDetection 2 (3 / 5) = 3 / 5 ∧
    |approxMinimaxDetection 2 (3 / 5) - minimaxDetection (Fin 21) (Fin 2) (3 / 5)| ≤ 8 / 21 ∧
    (8 / 21 : ℝ) < 1 / 2 := by
  obtain ⟨hm, hk, hndvd⟩ : 1 ≤ 21 ∧ 1 ≤ 2 ∧ ¬ (2 ∣ 21) := by decide
  obtain ⟨hlo, hhi⟩ : (21 : ℝ)⁻¹ ≤ 3 / 5 ∧ (3 / 5 : ℝ) ≤ 1 := by norm_num
  have hfloor : ⌊1 / (3 / 5 : ℝ)⌋₊ = 1 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hceil : ⌈1 / (3 / 5 : ℝ)⌉₊ = 2 := by rw [Nat.ceil_eq_iff (by decide)]; norm_num
  have happ : approxMinimaxDetection 2 (3 / 5) = 3 / 5 := by
    rw [approxMinimaxDetection_apply, hfloor, Fin.sum_univ_two]
    simp only [binomProbDist_apply, Fin.val_zero, Fin.val_one]; norm_num [Nat.choose]
  have herr := thm_approx_maxmin_detection hm hk hlo hhi
  rw [hceil] at herr
  exact ⟨hndvd, isBoundedInfDist_adversarialDist hm hlo hhi,
    isProbDist_nearlyBalancedPartitionDist 21 hk, happ, herr.trans_eq (by norm_num), by norm_num⟩
end NonVacuity
end Papers.arxiv_2505_08878
