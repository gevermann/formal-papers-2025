module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael de la Salle, "Random walk on
   hyperbolic groups and proper powers", arXiv:2508.05438v1, https://arxiv.org/abs/2508.05438v1.
   Original paper copyright (c) 2025 Mikael de la Salle, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Group.CayleyAction
public import Papers.arxiv_2508_05438.HyperbolicFacts
public import Papers.arxiv_2508_05438.WalkProbability

/-!
# Random-Walk Path Splicing ($k = 2$ Case and Prefix/Suffix Splitting)

This module establishes the finite-word splitting tools and the two-factor ($k = 2$) base case
of Lemma 2.1 (`\label{lem:geodesic1}`) from de la Salle's paper `arXiv:2508.05438`:

- `Papers.arxiv_2508_05438.compositionsFin`: the finset of $k$-tuples of natural numbers summing
  to $N$, together with membership and cardinality bounds.
- `Papers.arxiv_2508_05438.exists_finWord_of_cayleyWordLength_le` and
  `Papers.arxiv_2508_05438.finWordProd_prefix_mul_suffix`: finite-word factorization lemmas over
  the generating set $S$.
- `Papers.arxiv_2508_05438.coeff_pow_mul_le_coeff_pow_add`: idle-step padding lower bound for
  $\mu^{* (m + \Delta)}(g)$ using $\mu(1) > 0$.
- `Papers.arxiv_2508_05438.walkLaw_real_mulRandomWalk_mul_le`: two-factor ($k = 2$) random-walk
  splicing inequality bounding $\mathbf{P}(g_n = h_1 h_2)$ when
  $|h_1|_S + |h_2|_S \le |h_1 h_2|_S + K$.

## Source correspondence

- `RW_hyperbolic.tex` (`arXiv:2508.05438`):
  - `\label{lem:geodesic1}` ($k = 2$ base case: `walkLaw_real_mulRandomWalk_mul_le`; using
    $\log(\max(n, 2))$ in the logarithmic shift agrees with $\log n$ for all $n \ge 2$ while
    handling the $n \in \{0, 1\}$ edge cases).
-/

public section

namespace Papers.arxiv_2508_05438

open Filter Finset Function MeasureTheory Metric MonoidAlgebra ProbabilityTheory Set TauCeti
open scoped ENNReal MonoidAlgebra Pointwise

section Compositions

/-- The finset of all $k$-tuples `m : Fin k → ℕ` with `∑ i, m i = N`. -/
def compositionsFin (k N : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (N + 1)).filter fun m ↦ (∑ i : Fin k, m i) = N

/-- Definition unfolding for `compositionsFin`. -/
theorem compositionsFin_def (k N : ℕ) :
    compositionsFin k N =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.range (N + 1)).filter
        fun m ↦ (∑ i : Fin k, m i) = N := by rfl

/-- Membership characterization for `compositionsFin`. -/
@[simp]
theorem mem_compositionsFin {k N : ℕ} {m : Fin k → ℕ} :
    m ∈ compositionsFin k N ↔ (∑ i : Fin k, m i) = N := by
  simp only [compositionsFin_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : m i ≤ ∑ j : Fin k, m j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Cardinality upper bound for `compositionsFin`. -/
theorem card_compositionsFin_le (k N : ℕ) : (compositionsFin k N).card ≤ (N + 1) ^ k := by
  rw [compositionsFin_def]
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset]
  simp

end Compositions

section WordSplitting

variable {G : Type*} [Group G]

/-- Represent any element $u$ with $|u|_S \le m$ as the product of a length-$m$ word over $S$. -/
theorem exists_finWord_of_cayleyWordLength_le {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    {u : G} {m : ℕ} (hu : Group.cayleyWordLength S u ≤ m) :
    ∃ w : Fin m → S, finWordProd (fun i ↦ (w i).1) = u := by
  have hmem : u ∈ S ^ m := by
    rw [← Group.cayleyBall_def]
    exact hS.cayleyWordLength_le_iff.mp hu
  obtain ⟨l, hl_over, hl_len⟩ := Monoid.mem_pow_iff_exists_isWordOver.mp hmem
  obtain ⟨hl_mem, hl_prod⟩ := Monoid.isWordOver_iff.mp hl_over
  refine ⟨fun i : Fin m ↦ ⟨l[i.1]'(by omega), hl_mem _ (List.getElem_mem _)⟩, ?_⟩
  have hlist : List.ofFn (fun i : Fin m ↦ l[i.1]'(by omega)) = l :=
    List.ext_getElem (by simp [hl_len]) fun i hi1 hi2 ↦ by simp
  rw [finWordProd_def, hlist, hl_prod]

/-- Factor a finite word product into a prefix of length $t$ and a suffix of length $n - t$. -/
theorem finWordProd_prefix_mul_suffix {n t : ℕ} (ht : t ≤ n) (w : Fin n → G) :
    finWordProd (fun i : Fin t ↦ w ⟨i.1, by omega⟩) *
      finWordProd (fun i : Fin (n - t) ↦ w ⟨t + i.1, by omega⟩) = finWordProd w := by
  have hlist : List.ofFn (fun i : Fin t ↦ w ⟨i.1, by omega⟩) ++
      List.ofFn (fun i : Fin (n - t) ↦ w ⟨t + i.1, by omega⟩) = List.ofFn w := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
    by_cases hi : i < t
    · simp [hi, List.getElem_append_left]
    · have hge : t ≤ i := by omega
      rw [List.getElem_append_right (by simpa using hge)]
      simp [Nat.add_sub_of_le hge]
  simp only [finWordProd_def]
  rw [← List.prod_append, hlist]

private def spliceLeft {α : Type*} {n a t : ℕ} (ht : t ≤ n)
    (w : Fin n → α) (y : Fin a → α) : Fin (t + a) → α :=
  fun i ↦ if hi : i.1 < t then w ⟨i.1, by omega⟩ else y ⟨i.1 - t, by omega⟩

private def spliceRight {α : Type*} {n a t : ℕ} (ht : t ≤ n)
    (w : Fin n → α) (y : Fin a → α) : Fin (a + (n - t)) → α :=
  fun i ↦ if hi : i.1 < a then y ⟨i.1, hi⟩ else w ⟨t + (i.1 - a), by omega⟩

private lemma finWordProd_spliceLeft {n a t : ℕ} (ht : t ≤ n)
    (w : Fin n → G) (y : Fin a → G) :
    finWordProd (spliceLeft ht w y) =
      finWordProd (fun i : Fin t ↦ w ⟨i.1, by omega⟩) * finWordProd y := by
  have hlist : List.ofFn (spliceLeft ht w y) =
      List.ofFn (fun i : Fin t ↦ w ⟨i.1, by omega⟩) ++ List.ofFn y := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_ofFn, spliceLeft]
    by_cases hi : i < t
    · simp [hi, List.getElem_append_left]
    · have hge : t ≤ i := by omega
      rw [List.getElem_append_right (by simpa using hge)]
      simp [hi]
  rw [finWordProd_def, hlist, List.prod_append, finWordProd_def, finWordProd_def]

private lemma finWordProd_spliceRight {n a t : ℕ} (ht : t ≤ n)
    (w : Fin n → G) (y : Fin a → G) :
    finWordProd (spliceRight ht w y) =
      finWordProd y * finWordProd (fun i : Fin (n - t) ↦ w ⟨t + i.1, by omega⟩) := by
  have hlist : List.ofFn (spliceRight ht w y) =
      List.ofFn y ++ List.ofFn (fun i : Fin (n - t) ↦ w ⟨t + i.1, by omega⟩) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_ofFn, spliceRight]
    by_cases hi : i < a
    · simp [hi, List.getElem_append_left]
    · have hge : a ≤ i := by omega
      rw [List.getElem_append_right (by simpa using hge)]
      simp [hi]
  rw [finWordProd_def, hlist, List.prod_append, finWordProd_def, finWordProd_def]

private lemma eq_of_sigma_splice_eq {α : Type*} {n a₁ a₂ t₁ t₂ : ℕ}
    (ht₁ : t₁ ≤ n) (ht₂ : t₂ ≤ n)
    {w₁ w₂ : Fin n → α} {y₁ y₁' : Fin a₁ → α} {y₂ y₂' : Fin a₂ → α}
    (h : (⟨(t₁ + a₁, a₂ + (n - t₁)), (spliceLeft ht₁ w₁ y₁, spliceRight ht₁ w₁ y₂)⟩ :
        Σ p : ℕ × ℕ, (Fin p.1 → α) × (Fin p.2 → α)) =
        ⟨(t₂ + a₁, a₂ + (n - t₂)), (spliceLeft ht₂ w₂ y₁', spliceRight ht₂ w₂ y₂')⟩) :
    w₁ = w₂ := by
  have ht_eq : t₁ = t₂ := by
    have hp1 := congrArg (fun x ↦ x.1.1) h
    dsimp only at hp1; omega
  subst ht_eq
  have hpair : (spliceLeft ht₁ w₁ y₁, spliceRight ht₁ w₁ y₂) =
      (spliceLeft ht₁ w₂ y₁', spliceRight ht₁ w₂ y₂') :=
    eq_of_heq (Sigma.mk.inj h).2
  have hl : spliceLeft ht₁ w₁ y₁ = spliceLeft ht₁ w₂ y₁' := congrArg Prod.fst hpair
  have hr : spliceRight ht₁ w₁ y₂ = spliceRight ht₁ w₂ y₂' := congrArg Prod.snd hpair
  ext ⟨i, hi⟩
  by_cases hit : i < t₁
  · have h1 := congrFun hl ⟨i, by omega⟩
    simp only [spliceLeft, hit, ↓reduceDIte] at h1
    exact h1
  · have hnot : ¬ a₂ + (i - t₁) < a₂ := by omega
    have h2 := congrFun hr ⟨a₂ + (i - t₁), by omega⟩
    simp only [spliceRight, hnot, ↓reduceDIte] at h2
    have hidx : t₁ + (a₂ + (i - t₁) - a₂) = i := by omega
    simp only [hidx] at h2
    exact h2

private lemma prod_splice_weights₂ {α : Type*} {n a₁ a₂ t : ℕ} (ht : t ≤ n)
    (f : α → ℝ) (w : Fin n → α) (y₁ : Fin a₁ → α) (y₂ : Fin a₂ → α) :
    (∏ i : Fin (t + a₁), f (spliceLeft ht w y₁ i)) *
      (∏ j : Fin (a₂ + (n - t)), f (spliceRight ht w y₂ j)) =
    (∏ i : Fin n, f (w i)) * ((∏ r : Fin a₁, f (y₁ r)) * (∏ r : Fin a₂, f (y₂ r))) := by
  have h1 : (∏ i : Fin (t + a₁), f (spliceLeft ht w y₁ i)) =
      (∏ i : Fin t, f (w ⟨i.1, by omega⟩)) * (∏ r : Fin a₁, f (y₁ r)) := by
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [spliceLeft, i.2]
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [spliceLeft]
  have h2 : (∏ j : Fin (a₂ + (n - t)), f (spliceRight ht w y₂ j)) =
      (∏ r : Fin a₂, f (y₂ r)) * (∏ i : Fin (n - t), f (w ⟨t + i.1, by omega⟩)) := by
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [spliceRight, r.2]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [spliceRight]
  have h3 : (∏ i : Fin t, f (w ⟨i.1, by omega⟩)) *
      (∏ i : Fin (n - t), f (w ⟨t + i.1, by omega⟩)) = ∏ i : Fin n, f (w i) := by
    have hlist : List.ofFn (fun i : Fin t ↦ f (w ⟨i.1, by omega⟩)) ++
        List.ofFn (fun i : Fin (n - t) ↦ f (w ⟨t + i.1, by omega⟩)) =
        List.ofFn (fun i : Fin n ↦ f (w i)) := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
      by_cases hi : i < t
      · simp [hi, List.getElem_append_left]
      · have hge : t ≤ i := by omega
        rw [List.getElem_append_right (by simpa using hge)]
        simp [Nat.add_sub_of_le hge]
    rw [← List.prod_ofFn, ← List.prod_ofFn, ← List.prod_ofFn, ← List.prod_append, hlist]
  rw [h1, h2]
  calc ((∏ i : Fin t, f (w ⟨i.1, _⟩)) * (∏ r : Fin a₁, f (y₁ r))) *
        ((∏ r : Fin a₂, f (y₂ r)) * (∏ i : Fin (n - t), f (w ⟨t + i.1, _⟩)))
      = ((∏ i : Fin t, f (w ⟨i.1, _⟩)) * (∏ i : Fin (n - t), f (w ⟨t + i.1, _⟩))) *
          ((∏ r : Fin a₁, f (y₁ r)) * (∏ r : Fin a₂, f (y₂ r))) := by ring
    _ = (∏ i : Fin n, f (w i)) *
          ((∏ r : Fin a₁, f (y₁ r)) * (∏ r : Fin a₂, f (y₂ r))) := by rw [h3]

/-- Idle-step padding lower bound: if $1 \in \mathrm{supp}(\mu)$, then
$c^\Delta (\mu^{* m})(g) \le (\mu^{* (m + \Delta)})(g)$ where $c = \min_{s \in S} \mu(s)$. -/
theorem coeff_pow_mul_le_coeff_pow_add {μ : ℝ[G]} (hμ : μ.IsSymmetricProb)
    (h1 : (1 : G) ∈ μ.coeff.support) (m Δ : ℕ) (g : G) :
    (μ.coeff.support.inf' ⟨1, h1⟩ fun s ↦ μ.coeff s) ^ Δ * (μ ^ m).coeff g ≤
      (μ ^ (m + Δ)).coeff g := by
  classical
  have h1_ne : μ.coeff.support.Nonempty := ⟨1, h1⟩
  let c : ℝ := μ.coeff.support.inf' h1_ne fun s ↦ μ.coeff s
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [Finset.lt_inf'_iff]
    intro s hs
    exact lt_of_le_of_ne (hμ.coeff_nonneg s) (Ne.symm (Finsupp.mem_support_iff.mp hs))
  have hc_le_one : c ≤ μ.coeff 1 := Finset.inf'_le _ h1
  rw [coeff_pow_eq_sum_fin m g, coeff_pow_eq_sum_fin (m + Δ) g, Finset.mul_sum]
  let pad : (Fin m → μ.coeff.support) → (Fin (m + Δ) → μ.coeff.support) := fun w i ↦
    if hi : i.1 < m then w ⟨i.1, hi⟩ else ⟨1, h1⟩
  have hpad_inj : Set.InjOn pad ↑(Finset.univ.filter fun w : Fin m → μ.coeff.support ↦
      finWordProd (fun i ↦ (w i).1) = g) := by
    intro w₁ _ w₂ _ heq
    ext i
    have h := congrFun heq ⟨i.1, by omega⟩
    simp only [pad, i.2, ↓reduceDIte] at h
    exact congrArg Subtype.val h
  have hpad_mem : ∀ w ∈ Finset.univ.filter (fun w : Fin m → μ.coeff.support ↦
      finWordProd (fun i ↦ (w i).1) = g),
      pad w ∈ Finset.univ.filter fun w' : Fin (m + Δ) → μ.coeff.support ↦
        finWordProd (fun i ↦ (w' i).1) = g := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hlist : List.ofFn (fun i : Fin (m + Δ) ↦ (pad w i).1) =
        List.ofFn (fun i : Fin m ↦ (w i).1) ++ List.replicate Δ (1 : G) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      simp only [List.getElem_ofFn, pad]
      by_cases hi : i < m
      · simp [hi, List.getElem_append_left]
      · have hge : m ≤ i := by omega
        rw [List.getElem_append_right (by simpa using hge)]
        simp [hi]
    rw [finWordProd_def, hlist, List.prod_append, List.prod_replicate, one_pow, mul_one,
      ← finWordProd_def]
    exact hw
  refine Finset.sum_le_sum_of_injOn pad hpad_inj (Finset.image_subset_iff.mpr hpad_mem)
    (fun w _ ↦ ?_) fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hμ.coeff_nonneg _
  have hprod_pad : (∏ i : Fin (m + Δ), μ.coeff (pad w i).1) =
      (∏ i : Fin m, μ.coeff (w i).1) * (μ.coeff 1) ^ Δ := by
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [pad, i.2]
    · calc (∏ i : Fin Δ, μ.coeff (pad w (Fin.natAdd m i)).1)
          = ∏ _ : Fin Δ, μ.coeff 1 := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hnot : ¬ (m + i.1) < m := by omega
            simp [pad, hnot]
        _ = (μ.coeff 1) ^ Δ := by simp
  rw [hprod_pad, mul_comm (c ^ Δ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_pos.le hc_le_one Δ)
    (Finset.prod_nonneg fun _ _ ↦ hμ.coeff_nonneg _)

end WordSplitting

section TwoFactorSplicing

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- **Lemma 2.1 (`\label{lem:geodesic1}`, $k = 2$ case)**: if
$|h_1|_S + |h_2|_S \le |h_1 h_2|_S + K$ ($K \ge 2$) in a hyperbolic group with symmetric step
distribution $\mu$ supported on $S$, then
$\mathbf{P}(g_n = h_1 h_2)$ is bounded by a polynomial in $n$ times
$\sum_{n_1 + n_2 = n + \lfloor C \log(\max(n, 2)) \rfloor_+} \mathbf{P}(g_{n_1} = h_1)
\mathbf{P}(g_{n_2} = h_2)$. -/
theorem walkLaw_real_mulRandomWalk_mul_le {μ : ℝ[G]} (hμ : μ.IsSymmetricProb)
    (h1 : (1 : G) ∈ μ.coeff.support) (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤)
    [Fact (SimpleGraph.mulCayley (μ.coeff.support : Set G)).Connected]
    {δ : ℝ} (hδ : IsHyperbolicConst
      (SimpleGraph.mulCayley (μ.coeff.support : Set G)).toUnitMetricGraph.Point δ)
    {K : ℝ} (hK : 2 ≤ K) :
    ∃ (P : Polynomial ℝ) (C : ℝ), 0 ≤ C ∧ (∀ n : ℕ, 0 ≤ P.eval (n : ℝ)) ∧
      ∀ (n : ℕ) (h₁ h₂ : G),
        (Group.cayleyWordLength (μ.coeff.support : Set G) h₁ : ℝ) +
            (Group.cayleyWordLength (μ.coeff.support : Set G) h₂ : ℝ) ≤
          (Group.cayleyWordLength (μ.coeff.support : Set G) (h₁ * h₂) : ℝ) + K →
        (walkLaw μ).real {ω | Group.mulRandomWalk ω n = h₁ * h₂} ≤
          P.eval (n : ℝ) *
            ∑ p ∈ Finset.antidiagonal (n + ⌊C * Real.log (max (n : ℝ) 2)⌋₊),
              (walkLaw μ).real {ω | Group.mulRandomWalk ω p.1 = h₁} *
                (walkLaw μ).real {ω | Group.mulRandomWalk ω p.2 = h₂} := by
  classical
  have : Countable G := countable_of_closure_support_eq_top hgen
  let S : Set G := (μ.coeff.support : Set G)
  have hS_inv : S⁻¹ = S := Set.ext fun g ↦ by
    simp only [S, Set.mem_inv, Finset.mem_coe, hμ.inv_mem_support_iff]
  have hS : Group.IsFiniteSymmGenSet S :=
    ⟨μ.coeff.support.finite_toSet, h1, hS_inv, hgen⟩
  have h1_ne : μ.coeff.support.Nonempty := ⟨1, h1⟩
  let c : ℝ := μ.coeff.support.inf' h1_ne fun s ↦ μ.coeff s
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [Finset.lt_inf'_iff]
    intro s hs
    exact lt_of_le_of_ne (hμ.coeff_nonneg s) (Ne.symm (Finsupp.mem_support_iff.mp hs))
  have hc_le : ∀ s ∈ μ.coeff.support, c ≤ μ.coeff s := fun s hs ↦ Finset.inf'_le _ hs
  have hc_le_one : c ≤ 1 := by
    have h1_le : μ.coeff 1 ≤ 1 := by
      rw [← hμ.sum_support_coeff]
      exact Finset.single_le_sum (fun g _ ↦ hμ.coeff_nonneg g) h1
    exact (hc_le 1 h1).trans h1_le
  have hc_inv_ge_one : 1 ≤ c⁻¹ := (one_le_inv₀ hc_pos).mpr hc_le_one
  let C : ℝ := (2 * (K / 2 + δ) + 2) / Real.log 2 + 2 * δ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hδ0 := hδ.nonneg
    positivity
  have hC_bound : ∀ n : ℕ, 2 * (K / 2 + δ * (Real.log (max (n : ℝ) 2) + 1)) + 2 ≤
      C * Real.log (max (n : ℝ) 2) := fun n ↦ by
    have hlog_ge : Real.log 2 ≤ Real.log (max (n : ℝ) 2) :=
      Real.log_le_log zero_lt_two (le_max_right _ _)
    have hdiv_ge : 1 ≤ Real.log (max (n : ℝ) 2) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr hlog_ge
    have hpos_coeff : 0 ≤ 2 * (K / 2 + δ) + 2 := by linarith [hδ.nonneg, hK]
    have hmul : (2 * (K / 2 + δ) + 2) / Real.log 2 * Real.log (max (n : ℝ) 2) =
        (2 * (K / 2 + δ) + 2) * (Real.log (max (n : ℝ) 2) / Real.log 2) := by ring
    dsimp only [C]
    nlinarith
  let d_deg : ℕ := ⌈C * Real.log c⁻¹⌉₊
  let c₀ : ℝ := (c⁻¹) ^ ⌊C * Real.log 2⌋₊
  let P : Polynomial ℝ := Polynomial.C c₀ + Polynomial.monomial d_deg 1
  have hP_nonneg : ∀ n : ℕ, 0 ≤ P.eval (n : ℝ) := fun n ↦ by
    simp only [P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_monomial, one_mul]
    have hc₀_nn : 0 ≤ c₀ := by dsimp only [c₀]; positivity
    positivity
  refine ⟨P, C, hC_pos.le, hP_nonneg, ?_⟩
  intro n h₁ h₂ hquasi
  rw [walkLaw_real_mulRandomWalk_eq hμ n (h₁ * h₂)]
  simp_rw [walkLaw_real_mulRandomWalk_eq hμ _ h₁, walkLaw_real_mulRandomWalk_eq hμ _ h₂]
  set M : ℕ := ⌊C * Real.log (max (n : ℝ) 2)⌋₊
  have hM_gt : 2 * (K / 2 + δ * (Real.log (max (n : ℝ) 2) + 1)) + 1 < (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one (C * Real.log (max (n : ℝ) 2))
    linarith [hC_bound n]
  let a₀ : ℕ := M / 2
  let a₁ : ℕ := a₀ + M % 2
  let a₂ : ℕ := a₀
  have ha_sum : a₁ + a₂ = M := by dsimp [a₁, a₂, a₀]; omega
  have ha₀_lower : K / 2 + δ * (Real.log (max (n : ℝ) 2) + 1) ≤ (a₀ : ℝ) := by
    have hM_le : (M : ℝ) ≤ 2 * (a₀ : ℝ) + 1 := by
      have : M ≤ 2 * a₀ + 1 := by dsimp [a₀]; omega
      exact_mod_cast this
    linarith
  have hc_pow_bound : (c ^ M)⁻¹ ≤ P.eval (n : ℝ) := by
    rw [← inv_pow c M]
    simp only [P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_monomial, one_mul]
    by_cases hn2 : n < 2
    · have hlog_eq : Real.log (max (n : ℝ) 2) = Real.log 2 := by
        congr 1; exact max_eq_right (by exact_mod_cast (by omega : n ≤ 2))
      have hM_le_2 : M ≤ ⌊C * Real.log 2⌋₊ := by
        dsimp only [M]; rw [hlog_eq]
      have h1 : (c⁻¹) ^ M ≤ c₀ := pow_le_pow_right₀ hc_inv_ge_one hM_le_2
      exact le_add_of_le_of_nonneg h1 (by positivity)
    · have hn_ge2 : 2 ≤ n := by omega
      have hmax_eq : max (n : ℝ) 2 = (n : ℝ) := max_eq_left (by exact_mod_cast hn_ge2)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hM_le_real : (M : ℝ) ≤ C * Real.log (n : ℝ) := by
        have hM_nn : 0 ≤ C * Real.log (max (n : ℝ) 2) :=
          mul_nonneg hC_pos.le (Real.log_nonneg (by linarith [le_max_right (n : ℝ) 2]))
        have hfl := Nat.floor_le hM_nn
        dsimp only [M]
        rw [hmax_eq] at hfl ⊢
        exact hfl
      have hlog_cinv : 0 ≤ Real.log c⁻¹ := Real.log_nonneg hc_inv_ge_one
      have hlog_n : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hexp1 : Real.log c⁻¹ * (M : ℝ) ≤ Real.log (n : ℝ) * (d_deg : ℝ) := by
        have h1 : Real.log c⁻¹ * (M : ℝ) ≤ (C * Real.log c⁻¹) * Real.log (n : ℝ) := by
          calc Real.log c⁻¹ * (M : ℝ) = (M : ℝ) * Real.log c⁻¹ := by ring
            _ ≤ (C * Real.log (n : ℝ)) * Real.log c⁻¹ :=
                mul_le_mul_of_nonneg_right hM_le_real hlog_cinv
            _ = (C * Real.log c⁻¹) * Real.log (n : ℝ) := by ring
        calc Real.log c⁻¹ * (M : ℝ) ≤ (C * Real.log c⁻¹) * Real.log (n : ℝ) := h1
          _ ≤ (d_deg : ℝ) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlog_n
          _ = Real.log (n : ℝ) * (d_deg : ℝ) := by ring
      have hrpow_le : (c⁻¹) ^ M ≤ (n : ℝ) ^ d_deg := by
        rw [← Real.rpow_natCast (c⁻¹) M, ← Real.rpow_natCast (n : ℝ) d_deg,
          Real.rpow_def_of_pos (inv_pos.mpr hc_pos), Real.rpow_def_of_pos hn_pos]
        exact Real.exp_le_exp.mpr hexp1
      have hc₀_nn : 0 ≤ c₀ := by dsimp only [c₀]; positivity
      exact le_add_of_nonneg_of_le hc₀_nn hrpow_le
  let W := (Finset.univ : Finset (Fin n → μ.coeff.support)).filter
    fun w ↦ finWordProd (fun i ↦ (w i).1) = h₁ * h₂
  have hex_hit : ∀ w ∈ W, ∃ t : Fin (n + 1),
      Group.cayleyWordLength S ((finWordProd (fun i : Fin t.1 ↦
        (w ⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp t.2)⟩).1))⁻¹ * h₁) ≤ a₀ := by
    intro w hw
    have hw_prod : finWordProd (fun i ↦ (w i).1) = h₁ * h₂ := (Finset.mem_filter.mp hw).2
    let pref : ℕ → G := fun k ↦
      if hk : k ≤ n then finWordProd (fun i : Fin k ↦ (w ⟨i.1, lt_of_lt_of_le i.2 hk⟩).1)
      else h₁ * h₂
    have hpref0 : pref 0 = 1 := by simp [pref]
    have hprefn : pref n = h₁ * h₂ := by
      simp only [pref, le_rfl, ↓reduceDIte]
      exact hw_prod
    have hpref_step : ∀ (k : ℕ) (hk : k < n), pref (k + 1) = pref k * (w ⟨k, hk⟩).1 := by
      intro k hk
      have hk1 : k ≤ n := by omega
      have hk2 : k + 1 ≤ n := by omega
      simp only [pref, hk1, hk2, ↓reduceDIte]
      have hsucc := finWordProd_succ
        (fun i : Fin (k + 1) ↦ (w ⟨i.1, lt_of_lt_of_le i.2 hk2⟩).1)
      simpa using hsucc
    let path : ℕ → (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := fun k ↦ .vertex (pref k)
    have hpath_step : ∀ k < n, dist (path k) (path (k + 1)) ≤ 1 := by
      intro k hk
      dsimp only [path]
      rw [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
        hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_def, hpref_step k hk,
        inv_mul_cancel_left]
      have hmem1 : (w ⟨k, hk⟩).1 ∈ Group.cayleyBall S 1 := by
        rw [Group.cayleyBall_one]; exact (w ⟨k, hk⟩).2
      exact_mod_cast Group.cayleyWordLength_le_of_mem hmem1
    obtain ⟨t, ht_le, hdist_t⟩ := hδ.discrete_path_dist_le (max n 2) n path (le_max_left n 2)
      hpath_step (.vertex h₁)
    dsimp only [path] at hdist_t
    rw [hpref0, hprefn, SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
      hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_def, gromovProduct_eq,
      SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
      SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
      SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
      hS.dist_mulCayley_eq_cayleyWordDist, hS.dist_mulCayley_eq_cayleyWordDist,
      hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_def, Group.cayleyWordDist_def,
      Group.cayleyWordDist_def, mul_one, hS.cayleyWordLength_inv, inv_mul_cancel_left,
      inv_one, one_mul, Nat.cast_max, Nat.cast_ofNat] at hdist_t
    have hgp_le : ((Group.cayleyWordLength S h₁ : ℝ) + (Group.cayleyWordLength S h₂ : ℝ) -
        (Group.cayleyWordLength S (h₁ * h₂) : ℝ)) / 2 ≤ K / 2 := by linarith
    have hd_nat : (Group.cayleyWordLength S ((pref t)⁻¹ * h₁) : ℝ) ≤ (a₀ : ℝ) := by
      have hcomm : Group.cayleyWordLength S (h₁⁻¹ * pref t) =
          Group.cayleyWordLength S ((pref t)⁻¹ * h₁) := by
        rw [← hS.cayleyWordLength_inv, mul_inv_rev, inv_inv]
      rw [hcomm] at hdist_t
      linarith
    refine ⟨⟨t, Nat.lt_succ_of_le ht_le⟩, ?_⟩
    have hpref_eq : pref t = finWordProd (fun i : Fin t ↦ (w ⟨i.1, by omega⟩).1) := by
      simp [pref, ht_le]
    rw [← hpref_eq]
    exact_mod_cast hd_nat
  choose t_of ht_of using hex_hit
  have hex_y : ∀ (w : Fin n → μ.coeff.support) (hw : w ∈ W),
      ∃ (y₁ : Fin a₁ → μ.coeff.support) (y₂ : Fin a₂ → μ.coeff.support),
        finWordProd (fun i ↦ (y₁ i).1) =
          (finWordProd (fun i : Fin (t_of w hw).1 ↦
            (w ⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp (t_of w hw).2)⟩).1))⁻¹ * h₁ ∧
        finWordProd (fun i ↦ (y₂ i).1) =
          h₁⁻¹ * finWordProd (fun i : Fin (t_of w hw).1 ↦
            (w ⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp (t_of w hw).2)⟩).1) := by
    intro w hw
    let u := (finWordProd (fun i : Fin (t_of w hw).1 ↦
      (w ⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp (t_of w hw).2)⟩).1))⁻¹ * h₁
    have hu_le : Group.cayleyWordLength S u ≤ a₀ := ht_of w hw
    obtain ⟨y₁, hy₁⟩ :=
      exists_finWord_of_cayleyWordLength_le hS (hu_le.trans (Nat.le_add_right a₀ (M % 2)))
    have huinv_le : Group.cayleyWordLength S u⁻¹ ≤ a₂ := by
      rw [hS.cayleyWordLength_inv]; exact hu_le
    obtain ⟨y₂, hy₂⟩ := exists_finWord_of_cayleyWordLength_le hS huinv_le
    have huinv_eq : u⁻¹ =
        h₁⁻¹ * finWordProd (fun i : Fin (t_of w hw).1 ↦
          (w ⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp (t_of w hw).2)⟩).1) := by
      rw [mul_inv_rev, inv_inv]
    exact ⟨y₁, y₂, hy₁, hy₂.trans huinv_eq⟩
  choose y₁_of y₂_of hy₁_of hy₂_of using hex_y
  rw [coeff_pow_eq_sum_fin n (h₁ * h₂)]
  simp_rw [coeff_pow_eq_sum_fin _ h₁, coeff_pow_eq_sum_fin _ h₂]
  have hsum_le : c ^ M * ∑ w ∈ W, ∏ i : Fin n, μ.coeff (w i).1 ≤
      ∑ p ∈ Finset.antidiagonal (n + M),
        (∑ w₁ : Fin p.1 → μ.coeff.support with finWordProd (fun i ↦ (w₁ i).1) = h₁,
          ∏ i : Fin p.1, μ.coeff (w₁ i).1) *
        (∑ w₂ : Fin p.2 → μ.coeff.support with finWordProd (fun i ↦ (w₂ i).1) = h₂,
          ∏ i : Fin p.2, μ.coeff (w₂ i).1) := by
    let target := (Finset.antidiagonal (n + M)).sigma fun p ↦
      ((Finset.univ : Finset (Fin p.1 → μ.coeff.support)).filter
        fun w₁ ↦ finWordProd (fun i ↦ (w₁ i).1) = h₁) ×ˢ
      ((Finset.univ : Finset (Fin p.2 → μ.coeff.support)).filter
        fun w₂ ↦ finWordProd (fun i ↦ (w₂ i).1) = h₂)
    have hrhs_eq : ∑ p ∈ Finset.antidiagonal (n + M),
        (∑ w₁ : Fin p.1 → μ.coeff.support with finWordProd (fun i ↦ (w₁ i).1) = h₁,
          ∏ i : Fin p.1, μ.coeff (w₁ i).1) *
        (∑ w₂ : Fin p.2 → μ.coeff.support with finWordProd (fun i ↦ (w₂ i).1) = h₂,
          ∏ i : Fin p.2, μ.coeff (w₂ i).1) =
        ∑ x ∈ target, (∏ i : Fin x.1.1, μ.coeff (x.2.1 i).1) *
          (∏ j : Fin x.1.2, μ.coeff (x.2.2 j).1) := by
      dsimp only [target]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
    rw [hrhs_eq, Finset.mul_sum]
    let φ : (Fin n → μ.coeff.support) → Σ p : ℕ × ℕ,
        (Fin p.1 → μ.coeff.support) × (Fin p.2 → μ.coeff.support) := fun w ↦
      if hw : w ∈ W then
        let t := t_of w hw
        have ht : t.1 ≤ n := Nat.lt_succ_iff.mp t.2
        ⟨(t.1 + a₁, a₂ + (n - t.1)),
          (spliceLeft ht w (y₁_of w hw), spliceRight ht w (y₂_of w hw))⟩
      else
        ⟨(0, n + M), (fun _ ↦ ⟨1, h1⟩, fun _ ↦ ⟨1, h1⟩)⟩
    have hφ_mem : ∀ w ∈ W, φ w ∈ target := by
      intro w hw
      simp only [φ, hw, ↓reduceDIte, target, Finset.mem_sigma, Finset.mem_antidiagonal,
        Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      set t := t_of w hw
      have ht : t.1 ≤ n := Nat.lt_succ_iff.mp t.2
      refine ⟨by omega, ?_, ?_⟩
      · have hprod := finWordProd_spliceLeft ht (fun i ↦ (w i).1) (fun i ↦ (y₁_of w hw i).1)
        change finWordProd (fun i ↦ (spliceLeft ht w (y₁_of w hw) i).1) = h₁
        have heq_l : (fun i : Fin (t.1 + a₁) ↦ (spliceLeft ht w (y₁_of w hw) i).1) =
            spliceLeft ht (fun i ↦ (w i).1) (fun i ↦ (y₁_of w hw i).1) := by
          ext i; dsimp [spliceLeft]; split_ifs <;> rfl
        rw [heq_l, hprod, hy₁_of w hw, mul_inv_cancel_left]
      · have hprod := finWordProd_spliceRight ht (fun i ↦ (w i).1) (fun i ↦ (y₂_of w hw i).1)
        change finWordProd (fun i ↦ (spliceRight ht w (y₂_of w hw) i).1) = h₂
        have heq_r : (fun i : Fin (a₂ + (n - t.1)) ↦ (spliceRight ht w (y₂_of w hw) i).1) =
            spliceRight ht (fun i ↦ (w i).1) (fun i ↦ (y₂_of w hw i).1) := by
          ext i; dsimp [spliceRight]; split_ifs <;> rfl
        rw [heq_r, hprod, hy₂_of w hw]
        have hpref_suf := finWordProd_prefix_mul_suffix ht (fun i ↦ (w i).1)
        rw [(Finset.mem_filter.mp hw).2] at hpref_suf
        rw [mul_assoc, hpref_suf, inv_mul_cancel_left]
    have hφ_inj : Set.InjOn φ W := by
      intro w hw w' hw' heq
      have hwW : w ∈ W := Finset.mem_coe.mp hw
      have hw'W : w' ∈ W := Finset.mem_coe.mp hw'
      simp only [φ, hwW, hw'W, ↓reduceDIte] at heq
      exact eq_of_sigma_splice_eq (Nat.lt_succ_iff.mp (t_of w hwW).2)
        (Nat.lt_succ_iff.mp (t_of w' hw'W).2) heq
    refine Finset.sum_le_sum_of_injOn φ hφ_inj (Finset.image_subset_iff.mpr hφ_mem)
      (fun w hw ↦ ?_) fun x _ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hμ.coeff_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ hμ.coeff_nonneg _)
    have hφ_eq : φ w = ⟨((t_of w hw).1 + a₁, a₂ + (n - (t_of w hw).1)),
        (spliceLeft (Nat.lt_succ_iff.mp (t_of w hw).2) w (y₁_of w hw),
          spliceRight (Nat.lt_succ_iff.mp (t_of w hw).2) w (y₂_of w hw))⟩ := by
      simp only [φ, hw, ↓reduceDIte]
    rw [hφ_eq]
    dsimp only
    rw [prod_splice_weights₂ _ (fun s : μ.coeff.support ↦ μ.coeff s.1) w (y₁_of w hw) (y₂_of w hw)]
    have hy1_ge : c ^ a₁ ≤ ∏ r : Fin a₁, μ.coeff (y₁_of w hw r).1 := by
      calc c ^ a₁ = ∏ _ : Fin a₁, c := by simp
        _ ≤ ∏ r : Fin a₁, μ.coeff (y₁_of w hw r).1 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hc_pos.le) fun r _ ↦ hc_le _ (y₁_of w hw r).2
    have hy2_ge : c ^ a₂ ≤ ∏ r : Fin a₂, μ.coeff (y₂_of w hw r).1 := by
      calc c ^ a₂ = ∏ _ : Fin a₂, c := by simp
        _ ≤ ∏ r : Fin a₂, μ.coeff (y₂_of w hw r).1 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hc_pos.le) fun r _ ↦ hc_le _ (y₂_of w hw r).2
    have hprod_w_nn : 0 ≤ ∏ i : Fin n, μ.coeff (w i).1 :=
      Finset.prod_nonneg fun _ _ ↦ hμ.coeff_nonneg _
    have hprod_y1_nn : 0 ≤ ∏ r : Fin a₁, μ.coeff (y₁_of w hw r).1 :=
      Finset.prod_nonneg fun _ _ ↦ hμ.coeff_nonneg _
    calc c ^ M * ∏ i : Fin n, μ.coeff (w i).1
        = (∏ i : Fin n, μ.coeff (w i).1) * (c ^ a₁ * c ^ a₂) := by
          rw [← ha_sum, pow_add]; ring
      _ ≤ (∏ i : Fin n, μ.coeff (w i).1) *
            ((∏ r : Fin a₁, μ.coeff (y₁_of w hw r).1) *
              (∏ r : Fin a₂, μ.coeff (y₂_of w hw r).1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hy1_ge hy2_ge (pow_nonneg hc_pos.le a₂) hprod_y1_nn) hprod_w_nn
  calc ∑ w ∈ W, ∏ i : Fin n, μ.coeff (w i).1
      = (c ^ M)⁻¹ * (c ^ M * ∑ w ∈ W, ∏ i : Fin n, μ.coeff (w i).1) := by
        rw [inv_mul_cancel_left₀ (pow_ne_zero M hc_pos.ne')]
    _ ≤ P.eval (n : ℝ) * ∑ p ∈ Finset.antidiagonal (n + M),
          (∑ w₁ : Fin p.1 → μ.coeff.support with finWordProd (fun i ↦ (w₁ i).1) = h₁,
            ∏ i : Fin p.1, μ.coeff (w₁ i).1) *
          (∑ w₂ : Fin p.2 → μ.coeff.support with finWordProd (fun i ↦ (w₂ i).1) = h₂,
            ∏ i : Fin p.2, μ.coeff (w₂ i).1) :=
        mul_le_mul hc_pow_bound hsum_le (mul_nonneg (pow_nonneg hc_pos.le M)
          (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hμ.coeff_nonneg _))
          (hP_nonneg n)

end TwoFactorSplicing

end Papers.arxiv_2508_05438
