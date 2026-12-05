module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh Vishnu Avhad, Ananya Lahiri,
   Sudheesh K. Kattumannil, "On testing the class of symmetry using entropy characterization and
   empirical likelihood approach", arXiv:2505.08565, https://arxiv.org/abs/2505.08565. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.08565/README.md.
-/

public import Papers.arxiv_2505_08565.Defs
public import Papers.arxiv_2505_08565.UStatAndOrderStat
public import PaperLib.Statistics.Resampling.Bootstrap
public import TauCeti.Probability.Quantile

/-!
# Nonparametric Bootstrap Critical Region and Quantile Properties

Formalization of Algorithm 1 (`\label{alg:bootstrap}`, `04symmetric.tex` lines 426–444) of Avhad,
Lahiri, and Kattumannil (`arXiv:2505.08565`), "On testing the class of symmetry using entropy
characterization and empirical likelihood approach", proved under standard Lean axioms.

## Main declarations and source correspondence (`\label{alg:bootstrap}`)

- `measurable_symmetryUStat`, `isProbabilityMeasure_bootstrapLaw_symmetryUStat`,
  `bootstrapLaw_symmetryUStat_comp_perm`, `bootstrapLaw_symmetryUStat_eq_map_uniformOn`: Borel
  measurability, probability-measure property, permutation invariance, and uniform resampling
  representation of the bootstrap law of $\widehat{\Delta}_n$.
- `bootstrapReject_symm_iff`, `bootstrapReject_neg_iff`, `bootstrapReject_mono_left`,
  `bootstrapReject_mono_right`: symmetry, sign-reflection invariance, and threshold monotonicity
  of the two-sided rejection region.
- `bootstrapQuantile_le_of_alpha_le_one`, `bootstrapQuantile_tail_bounds`: ordering and
  level-$\alpha$ tail bounds for $C_1 = Q_{\mathrm{boot}}(\alpha / 2)$ and
  $C_2 = Q_{\mathrm{boot}}(1 - \alpha / 2)$.
- `measureReal_bootstrapLaw_symmetryUStat_sub_integral_ge_le`: conditional McDiarmid right-tail
  concentration for bounded samples.
-/

public section

namespace Papers.arxiv_2505_08565

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Measurability, Permutation Invariance, and Rejection Region (`\label{alg:bootstrap}`) -/

section BootstrapProperties

private lemma symmetryKernel_cons_vec (x z₁ z₂ : ℝ) :
    symmetryKernel (Fin.cons x ![z₁, z₂]) =
      (1 / 2 : ℝ) * (max x (max z₁ z₂) + min x (min z₁ z₂)) -
        (1 / 3 : ℝ) * (x + z₁ + z₂) := by
  rw [symmetryKernel_apply, max_assoc, min_assoc]; rfl

private lemma kernel_cons_sub_le {x y z₁ z₂ : ℝ} (hxy : x ≤ y) :
    symmetryKernel (Fin.cons y ![z₁, z₂]) - symmetryKernel (Fin.cons x ![z₁, z₂]) ≤
      (1 / 6 : ℝ) * (y - x) := by
  rw [symmetryKernel_cons_vec, symmetryKernel_cons_vec]
  set zmax := max z₁ z₂
  set zmin := min z₁ z₂
  have hz : zmin ≤ zmax := min_le_max
  have hbound : (max y zmax - max x zmax) + (min y zmin - min x zmin) ≤ y - x := by
    rcases le_total zmax x with h1 | h1
    · rw [max_eq_left (h1.trans hxy), max_eq_left h1,
        min_eq_right (hz.trans (h1.trans hxy)), min_eq_right (hz.trans h1)]
      linarith
    · rcases le_total y zmax with h2 | h2
      · rw [max_eq_right h2, max_eq_right h1, sub_self, zero_add]
        rcases le_total zmin x with h3 | h3
        · rw [min_eq_right (h3.trans hxy), min_eq_right h3]; linarith
        · rcases le_total y zmin with h4 | h4
          · rw [min_eq_left h4, min_eq_left h3]
          · rw [min_eq_right h4, min_eq_left h3]; linarith
      · rw [max_eq_left h2, max_eq_right h1]
        rcases le_total zmin x with h3 | h3
        · rw [min_eq_right (h3.trans hxy), min_eq_right h3]; linarith
        · rw [min_eq_right (hz.trans h2), min_eq_left h3]; linarith
  linarith

/-- The degree-$3$ $U$-statistic `symmetryUStat` is Borel measurable on
$\mathrm{Fin}\, n \to \mathbb{R}$. -/
theorem measurable_symmetryUStat {n : ℕ} : Measurable (symmetryUStat : (Fin n → ℝ) → ℝ) := by
  rw [symmetryUStat_def]
  have hsum : Measurable fun x : Fin n → ℝ ↦ ∑ e : Fin 3 ↪ Fin n, symmetryKernel (x ∘ e) :=
    Finset.measurable_fun_sum Finset.univ fun e _ ↦
      measurable_symmetryKernel.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i))
  have heq : (orderedUStatistic symmetryKernel : (Fin n → ℝ) → ℝ) =
      fun x ↦ ((Fintype.card (Fin 3 ↪ Fin n) : ℕ) : ℝ)⁻¹ *
        ∑ e : Fin 3 ↪ Fin n, symmetryKernel (x ∘ e) := by
    ext x; rw [orderedUStatistic_def, smul_eq_mul]
  rw [heq]
  exact hsum.const_mul _

/-- The bootstrap law of `symmetryUStat` is a probability measure whenever the sample size is
nonzero. -/
theorem isProbabilityMeasure_bootstrapLaw_symmetryUStat {m n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    IsProbabilityMeasure (bootstrapLaw (Fin m) symmetryUStat x) :=
  isProbabilityMeasure_bootstrapLaw_of_measurable measurable_symmetryUStat x

/-- Reindexing the observed sample $x$ by any permutation $\sigma \in S_n$ leaves the bootstrap
law of `symmetryUStat` invariant. -/
theorem bootstrapLaw_symmetryUStat_comp_perm {m n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) :
    bootstrapLaw (Fin m) symmetryUStat (x ∘ σ) = bootstrapLaw (Fin m) symmetryUStat x :=
  bootstrapLaw_comp_equiv (Fin m) symmetryUStat σ x

/-- Algorithm 1 (`\label{alg:bootstrap}`): the bootstrap law of `symmetryUStat` is the pushforward
of the uniform law on resampling index vectors `idx : Fin n → Fin n` along
`idx ↦ symmetryUStat (bootstrapResample x idx)`. -/
theorem bootstrapLaw_symmetryUStat_eq_map_uniformOn {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    bootstrapLaw (Fin n) symmetryUStat x =
      (uniformOn (Set.univ : Set (Fin n → Fin n))).map
        (fun idx ↦ symmetryUStat (bootstrapResample x idx)) := by
  rw [bootstrapLaw_def, bootstrapSampleLaw_eq_map_uniformOn,
    Measure.map_map measurable_symmetryUStat (measurable_of_finite _)]
  simp_rw [bootstrapResample_def]; rfl

/-- Symmetric critical bounds $(-C, C)$ reduce the two-sided rejection rule `bootstrapReject` to
$C < |\widehat{\Delta}_n|$. -/
theorem bootstrapReject_symm_iff {Δ_hat C : ℝ} :
    bootstrapReject Δ_hat (-C) C ↔ C < |Δ_hat| := by
  rw [bootstrapReject_iff, lt_abs]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) Or.inl,
    fun h ↦ h.elim Or.inr (fun h2 ↦ Or.inl (by linarith))⟩

/-- Sign reflection invariance of the two-sided rejection rule `bootstrapReject`. -/
theorem bootstrapReject_neg_iff {Δ_hat C₁ C₂ : ℝ} :
    bootstrapReject (-Δ_hat) (-C₂) (-C₁) ↔ bootstrapReject Δ_hat C₁ C₂ := by
  simp only [bootstrapReject_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith))⟩

/-- Raising the lower critical bound $C_1 \le C_1'$ enlarges the rejection region of
`bootstrapReject`. -/
theorem bootstrapReject_mono_left {Δ_hat C₁ C₁' C₂ : ℝ} (h : C₁ ≤ C₁') :
    bootstrapReject Δ_hat C₁ C₂ → bootstrapReject Δ_hat C₁' C₂ := by
  simp only [bootstrapReject_iff]
  exact fun hrej ↦ hrej.elim (fun h1 ↦ Or.inl (h1.trans_le h)) Or.inr

/-- Lowering the upper critical bound $C_2' \le C_2$ enlarges the rejection region of
`bootstrapReject`. -/
theorem bootstrapReject_mono_right {Δ_hat C₁ C₂ C₂' : ℝ} (h : C₂' ≤ C₂) :
    bootstrapReject Δ_hat C₁ C₂ → bootstrapReject Δ_hat C₁ C₂' := by
  simp only [bootstrapReject_iff]
  exact fun hrej ↦ hrej.elim Or.inl (fun h2 ↦ Or.inr (h.trans_lt h2))

/-! ### 2. Bootstrap Critical Quantiles (Algorithm 1, `\label{alg:bootstrap}`) -/

/-- For any significance level $\alpha \in (0, 1]$, the lower bootstrap critical value
$C_1 = Q_{\mathrm{boot}}(\alpha / 2)$ does not exceed the upper bootstrap critical value
$C_2 = Q_{\mathrm{boot}}(1 - \alpha / 2)$ (Algorithm 1, `\label{alg:bootstrap}`). -/
theorem bootstrapQuantile_le_of_alpha_le_one {n : ℕ} [NeZero n] (x : Fin n → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (bootstrapLaw (Fin n) symmetryUStat x).quantile (α / 2) ≤
      (bootstrapLaw (Fin n) symmetryUStat x).quantile (1 - α / 2) :=
  Measure.monotoneOn_quantile (bootstrapLaw (Fin n) symmetryUStat x)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- Level-$\alpha$ lower and upper tail bounds for the empirical bootstrap quantiles
$C_1 = Q_{\mathrm{boot}}(\alpha / 2)$ and $C_2 = Q_{\mathrm{boot}}(1 - \alpha / 2)$
(Algorithm 1, `\label{alg:bootstrap}`). -/
theorem bootstrapQuantile_tail_bounds {n : ℕ} [NeZero n] (x : Fin n → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (bootstrapLaw (Fin n) symmetryUStat x).real
        (Set.Iio ((bootstrapLaw (Fin n) symmetryUStat x).quantile (α / 2))) ≤ α / 2 ∧
      1 - α / 2 ≤
        cdf (bootstrapLaw (Fin n) symmetryUStat x)
          ((bootstrapLaw (Fin n) symmetryUStat x).quantile (1 - α / 2)) ∧
      (bootstrapLaw (Fin n) symmetryUStat x).real
          (Set.Ioi ((bootstrapLaw (Fin n) symmetryUStat x).quantile (1 - α / 2))) ≤
        α / 2 := by
  have hprob : IsProbabilityMeasure (bootstrapLaw (Fin n) symmetryUStat x) :=
    isProbabilityMeasure_bootstrapLaw_symmetryUStat x
  have hcdf :
      1 - α / 2 ≤
        cdf (bootstrapLaw (Fin n) symmetryUStat x)
          ((bootstrapLaw (Fin n) symmetryUStat x).quantile (1 - α / 2)) :=
    (Measure.quantile_le_iff (bootstrapLaw (Fin n) symmetryUStat x)
      (by linarith : 0 < 1 - α / 2) (by linarith : 1 - α / 2 < 1)).mp le_rfl
  refine ⟨Measure.measureReal_Iio_quantile_le (bootstrapLaw (Fin n) symmetryUStat x)
    (by linarith : 0 < α / 2), hcdf, ?_⟩
  rw [← survivalFun_eq_measureReal_Ioi, survivalFun_def]
  linarith

/-! ### 3. Conditional Bootstrap Concentration -/

private lemma abs_symmetryKernel_cons_sub_le {s t z₁ z₂ a b : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |symmetryKernel (Fin.cons t ![z₁, z₂]) - symmetryKernel (Fin.cons s ![z₁, z₂])| ≤
      (1 / 3 : ℝ) * (b - a) := by
  have htwo : ∀ u v : ℝ, u ≤ v →
      -(1 / 3 : ℝ) * (v - u) ≤
        symmetryKernel (Fin.cons v ![z₁, z₂]) - symmetryKernel (Fin.cons u ![z₁, z₂]) ∧
      symmetryKernel (Fin.cons v ![z₁, z₂]) - symmetryKernel (Fin.cons u ![z₁, z₂]) ≤
        (1 / 6 : ℝ) * (v - u) := fun u v huv ↦ by
    refine ⟨?_, kernel_cons_sub_le huv⟩
    rw [symmetryKernel_cons_vec, symmetryKernel_cons_vec]
    have hmax : max u (max z₁ z₂) ≤ max v (max z₁ z₂) := max_le_max_right _ huv
    have hmin : min u (min z₁ z₂) ≤ min v (min z₁ z₂) := min_le_min_right _ huv
    linarith
  rcases le_total s t with hst | hts
  · have h := htwo s t hst
    have hvu : t - s ≤ b - a := by linarith [hs.1, ht.2]
    rw [abs_le]; constructor <;> nlinarith
  · have h := htwo t s hts
    have hvu : s - t ≤ b - a := by linarith [ht.1, hs.2]
    rw [abs_sub_comm, abs_le]; constructor <;> nlinarith

private lemma abs_symmetryKernel_diff_le_of_coord {y y' : Fin 3 → ℝ} {a b : ℝ}
    (hy : ∀ j, y j ∈ Icc a b) (hy' : ∀ j, y' j ∈ Icc a b) (k₀ : Fin 3)
    (heq : ∀ j, j ≠ k₀ → y j = y' j) :
    |symmetryKernel y - symmetryKernel y'| ≤ (1 / 3 : ℝ) * (b - a) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 k₀
  rw [← isSymmetricKernel_symmetryKernel σ y, ← isSymmetricKernel_symmetryKernel σ y']
  have hcons : ∀ z : Fin 3 → ℝ, z ∘ σ = Fin.cons (z k₀) ![z (σ 1), z (σ 2)] := fun z ↦ by
    ext j; fin_cases j <;> simp [σ]
  rw [hcons y, hcons y']
  have hne : ∀ idx : Fin 3, idx ≠ 0 → σ idx ≠ k₀ := fun idx h0 h ↦
    h0 (σ.injective (h.trans (Equiv.swap_apply_left 0 k₀).symm))
  rw [heq (σ 1) (hne 1 (by decide)), heq (σ 2) (hne 2 (by decide)), abs_sub_comm]
  exact abs_symmetryKernel_cons_sub_le (hy k₀) (hy' k₀)

private lemma card_emb_mem_range_le (m : ℕ) (i : Fin m) :
    (Finset.univ.filter fun e : Fin 3 ↪ Fin m ↦ i ∈ Set.range e).card ≤
      3 * ((m - 1).descFactorial 2) := by
  classical
  have hsub : (Finset.univ.filter fun e : Fin 3 ↪ Fin m ↦ i ∈ Set.range e) ⊆
      Finset.univ.biUnion fun k₀ : Fin 3 ↦
        Finset.univ.filter fun e : Fin 3 ↪ Fin m ↦ e k₀ = i := fun e he ↦ by
    obtain ⟨k₀, hk₀⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_biUnion.mpr ⟨k₀, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
  have hfib : ∀ k₀ : Fin 3,
      (Finset.univ.filter fun e : Fin 3 ↪ Fin m ↦ e k₀ = i).card ≤
        (m - 1).descFactorial 2 := fun k₀ ↦ by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 k₀
    let φ : {e : Fin 3 ↪ Fin m // e k₀ = i} → (Fin 2 ↪ {j : Fin m // j ≠ i}) := fun e ↦
      ⟨fun b ↦ ⟨e.1 (σ b.succ), fun h ↦ by
        have h0 := e.1.injective (h.trans e.2.symm)
        exact Fin.succ_ne_zero b (σ.injective (h0.trans (by simp [σ])))⟩,
        fun _ _ h ↦ Fin.succ_injective _ (σ.injective (e.1.injective (congrArg Subtype.val h)))⟩
    have hφ : Function.Injective φ := fun e₁ e₂ h ↦ Subtype.ext (DFunLike.ext _ _ fun c ↦ by
      by_cases hck : c = k₀
      · subst hck; exact e₁.2.trans e₂.2.symm
      · have hne0 : σ c ≠ 0 := fun h0 ↦ hck (by
          have : σ (σ c) = σ 0 := congrArg σ h0
          simpa [σ] using this)
        obtain ⟨b, hb⟩ := Fin.exists_succ_eq.mpr hne0
        have hfb := congrArg Subtype.val (DFunLike.congr_fun h b)
        change (e₁.1 (σ b.succ) : Fin m) = (e₂.1 (σ b.succ) : Fin m) at hfb
        rw [hb] at hfb
        simpa [σ] using hfb)
    rw [← Fintype.card_subtype]
    refine (Fintype.card_le_of_injective φ hφ).trans_eq ?_
    rw [Fintype.card_embedding_eq, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_unique]
  exact (Finset.sum_le_sum fun k₀ _ ↦ hfib k₀).trans_eq (by simp)

private lemma symmetryUStat_clamped_bounded_diff {m : ℕ} (hm : 3 ≤ m) {a b : ℝ} (hab : a ≤ b)
    (i : Fin m) (y y' : Fin m → ℝ) (hy : ∀ l, l ≠ i → y l = y' l) :
    |symmetryUStat (fun j ↦ max a (min (y j) b)) -
        symmetryUStat (fun j ↦ max a (min (y' j) b))| ≤
      (b - a) / (m : ℝ) := by
  classical
  let z : Fin m → ℝ := fun j ↦ max a (min (y j) b)
  let z' : Fin m → ℝ := fun j ↦ max a (min (y' j) b)
  have hz_mem : ∀ j, z j ∈ Icc a b := fun j ↦ ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hz'_mem : ∀ j, z' j ∈ Icc a b := fun j ↦ ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hN_eq : Fintype.card (Fin 3 ↪ Fin m) = m * (m - 1).descFactorial 2 := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    have hm1 : 1 ≤ m := by omega
    have hstep := Nat.succ_descFactorial_succ (m - 1) 2
    rwa [Nat.sub_add_cancel hm1] at hstep
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdesc_pos : (0 : ℝ) < ((m - 1).descFactorial 2 : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (Fintype.card (Fin 3 ↪ Fin m) : ℝ) := by
    rw [hN_eq]; push_cast; positivity
  rw [symmetryUStat_apply, symmetryUStat_apply, orderedUStatistic_def, orderedUStatistic_def,
    smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hN_pos), ← Finset.sum_sub_distrib]
  let hit : Finset (Fin 3 ↪ Fin m) :=
    Finset.univ.filter fun e : Fin 3 ↪ Fin m ↦ i ∈ Set.range e
  have hterm : ∀ e : Fin 3 ↪ Fin m,
      |symmetryKernel (z ∘ e) - symmetryKernel (z' ∘ e)| ≤
        if e ∈ hit then (1 / 3 : ℝ) * (b - a) else 0 := fun e ↦ by
    split_ifs with he
    · obtain ⟨k₀, hk₀⟩ := (Finset.mem_filter.mp he).2
      refine abs_symmetryKernel_diff_le_of_coord (fun j ↦ hz_mem (e j)) (fun j ↦ hz'_mem (e j))
        k₀ fun j hj ↦ ?_
      simp [z, z', hy (e j) (fun h ↦ hj (e.injective (h.trans hk₀.symm)))]
    · have hnotin : i ∉ Set.range e := by simpa [hit] using he
      have heq : z ∘ e = z' ∘ e := by
        ext j; simp [z, z', hy (e j) (fun h ↦ hnotin ⟨j, h⟩)]
      simp [heq]
  calc ((Fintype.card (Fin 3 ↪ Fin m) : ℕ) : ℝ)⁻¹ *
        |∑ e : Fin 3 ↪ Fin m, (symmetryKernel (z ∘ e) - symmetryKernel (z' ∘ e))|
      ≤ ((Fintype.card (Fin 3 ↪ Fin m) : ℕ) : ℝ)⁻¹ *
          ∑ e : Fin 3 ↪ Fin m, |symmetryKernel (z ∘ e) - symmetryKernel (z' ∘ e)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((Fintype.card (Fin 3 ↪ Fin m) : ℕ) : ℝ)⁻¹ *
          ∑ e : Fin 3 ↪ Fin m, (if e ∈ hit then (1 / 3 : ℝ) * (b - a) else 0) := by
        gcongr; exact hterm _
    _ = ((Fintype.card (Fin 3 ↪ Fin m) : ℕ) : ℝ)⁻¹ *
          ((hit.card : ℝ) * ((1 / 3 : ℝ) * (b - a))) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Fintype.card (Fin 3 ↪ Fin m) : ℕ) : ℝ)⁻¹ *
          ((3 * ((m - 1).descFactorial 2 : ℝ)) * ((1 / 3 : ℝ) * (b - a))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by exact_mod_cast card_emb_mem_range_le m i)
            (mul_nonneg (by norm_num) (sub_nonneg.mpr hab)))
          (inv_pos.mpr hN_pos).le
    _ = (b - a) / (m : ℝ) := by
        rw [hN_eq]; push_cast; field_simp [hm_pos.ne', hdesc_pos.ne']

private lemma measureReal_bootstrapSampleLaw_clamped_symmetryUStat_sub_integral_ge_le
    {m n : ℕ} (hm : 3 ≤ m) [NeZero n] (x : Fin n → ℝ) {a b ε : ℝ} (hab : a < b) (hε : 0 ≤ ε) :
    let T : (Fin m → ℝ) → ℝ := fun y ↦ symmetryUStat (fun j ↦ max a (min (y j) b))
    (bootstrapSampleLaw (Fin m) x).real
        {y : Fin m → ℝ | ε ≤ T y - ∫ z, T z ∂bootstrapSampleLaw (Fin m) x} ≤
      Real.exp (-2 * (m : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  intro T
  have hclamp_m : Measurable (fun u : ℝ ↦ max a (min u b)) :=
    measurable_const.max (measurable_id.min measurable_const)
  have hT_m : Measurable T := measurable_symmetryUStat.comp
    (measurable_pi_iff.mpr fun j ↦ hclamp_m.comp (measurable_pi_apply j))
  let c : Fin m → ℝ := fun _ ↦ (b - a) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hc_nn : 0 ≤ (b - a) / (m : ℝ) := div_nonneg hba_pos.le hm_pos.le
  have hc_pos : 0 < ∑ i : Fin m, (max (c i) 0) ^ 2 := by
    simp only [c, max_eq_left hc_nn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    positivity
  have hsum_eq :
      2 * ((1 / 4 : ℝ) * ∑ i : Fin m, (max (c i) 0) ^ 2) = (b - a) ^ 2 / (2 * (m : ℝ)) := by
    simp only [c, max_eq_left hc_nn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hm_pos.ne']; norm_num
  have hconc := measureReal_bootstrapSampleLaw_sub_integral_ge_le x hT_m c
    (fun i y y' hy ↦ symmetryUStat_clamped_bounded_diff hm hab.le i y y' hy) hc_pos hε
  rw [hsum_eq] at hconc
  convert hconc using 2
  field_simp [hba_pos.ne', hm_pos.ne']

/-- Conditional McDiarmid right-tail concentration for `bootstrapLaw (Fin m) symmetryUStat x` when
all observed sample values lie in $[a, b]$. -/
theorem measureReal_bootstrapLaw_symmetryUStat_sub_integral_ge_le
    {m n : ℕ} (hm : 3 ≤ m) [NeZero n] (x : Fin n → ℝ) {a b ε : ℝ} (hab : a < b)
    (hx : ∀ k : Fin n, x k ∈ Set.Icc a b) (hε : 0 ≤ ε) :
    (bootstrapLaw (Fin m) symmetryUStat x).real
        {z : ℝ | ε ≤ z - ∫ w, w ∂bootstrapLaw (Fin m) symmetryUStat x} ≤
      Real.exp (-2 * (m : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  let T : (Fin m → ℝ) → ℝ := fun y ↦ symmetryUStat (fun j ↦ max a (min (y j) b))
  have hclamp_eq : ∀ k : Fin m → Fin n, T (fun j ↦ x (k j)) = symmetryUStat (fun j ↦ x (k j)) :=
    fun k ↦ by
      have hpt : (fun j ↦ max a (min (x (k j)) b)) = fun j ↦ x (k j) := by
        ext j; rw [min_eq_left (hx (k j)).2, max_eq_right (hx (k j)).1]
      simp [T, hpt]
  have hclamp_m : Measurable (fun u : ℝ ↦ max a (min u b)) :=
    measurable_const.max (measurable_id.min measurable_const)
  have hT_m : Measurable T := measurable_symmetryUStat.comp
    (measurable_pi_iff.mpr fun j ↦ hclamp_m.comp (measurable_pi_apply j))
  have hint_eq :
      ∫ w, w ∂bootstrapLaw (Fin m) symmetryUStat x = ∫ z, T z ∂bootstrapSampleLaw (Fin m) x := by
    change ∫ z, id z ∂bootstrapLaw (Fin m) symmetryUStat x = _
    rw [integral_bootstrapLaw measurable_symmetryUStat stronglyMeasurable_id x,
      integral_bootstrapSampleLaw hT_m.stronglyMeasurable x]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (hclamp_eq k).symm
  have hmeas_set :
      MeasurableSet {z : ℝ | ε ≤ z - ∫ w, w ∂bootstrapLaw (Fin m) symmetryUStat x} :=
    measurableSet_le measurable_const (measurable_id.sub measurable_const)
  have hae_eq : ∀ᵐ y ∂bootstrapSampleLaw (Fin m) x, T y = symmetryUStat y := by
    have hmeas_neq : MeasurableSet {y | ¬ T y = symmetryUStat y} :=
      (measurableSet_eq_fun hT_m measurable_symmetryUStat).compl
    rw [bootstrapSampleLaw_eq_map_uniformOn, ae_iff,
      Measure.map_apply (measurable_of_finite _) hmeas_neq]
    have hemp : (fun (k : Fin m → Fin n) j ↦ x (k j)) ⁻¹'
        {y | ¬ T y = symmetryUStat y} = ∅ := by
      ext k; simp [hclamp_eq k]
    rw [hemp, measure_empty]
  have hprob_eq :
      (bootstrapLaw (Fin m) symmetryUStat x).real
          {z : ℝ | ε ≤ z - ∫ w, w ∂bootstrapLaw (Fin m) symmetryUStat x} =
        (bootstrapSampleLaw (Fin m) x).real
          {y : Fin m → ℝ | ε ≤ T y - ∫ z, T z ∂bootstrapSampleLaw (Fin m) x} := by
    rw [Measure.real, bootstrapLaw_apply measurable_symmetryUStat x hmeas_set, ← measureReal_def]
    refine measureReal_congr ?_
    filter_upwards [hae_eq] with y hy
    simp [hy, hint_eq]
  rw [hprob_eq]
  exact measureReal_bootstrapSampleLaw_clamped_symmetryUStat_sub_integral_ge_le hm x hab hε

end BootstrapProperties

end Papers.arxiv_2505_08565
