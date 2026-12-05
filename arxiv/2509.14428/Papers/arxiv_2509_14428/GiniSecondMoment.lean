module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haolin Zou, Heyuan Yao, Victor H. de la Peña,
   "A Scalable Formula for the Moments of a Family of Self-Normalized Statistics",
   arXiv:2509.14428 (v1), https://arxiv.org/abs/2509.14428v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14428.GiniMoments

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Second Moment of the Sample Gini Coefficient

This file formalizes the combinatorial overlap square expansion of the sample Gini numerator and
the raw and ratio-form second-moment representations of $\widehat{G}$ via exponential tilting from
Haolin Zou, Heyuan Yao, and Victor H. de la Peña, *A Scalable Formula for the Moments of a Family of
Self-Normalized Statistics* (`arXiv:2509.14428v1`), in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2509_14428.integral_sum_abs_sub_sq_pi`: the product expansion
  $\mathbb{E}[(\sum_{i \neq j} |X_i - X_j|)^2] = 2n(n-1)\xi_2 + 4n(n-1)(n-2)\xi_1 +
  n(n-1)(n-2)(n-3)\xi_0$.
* `Papers.arxiv_2509_14428.giniXiTiltRatio0`,
  `Papers.arxiv_2509_14428.giniXiTiltRatio1`, and
  `Papers.arxiv_2509_14428.giniXiTiltRatio2`: the tilted overlap ratios
  $h_k(\lambda) = \xi_k(\mu^{(\lambda)}) / \xi_k(\mu)$ for $k = 0, 1, 2$.
* `Papers.arxiv_2509_14428.expectation_sampleGini_sq` and
  `Papers.arxiv_2509_14428.expectation_sampleGini_sq_ratio_form`: second-moment representations
  of $\widehat{G}$ in both raw and ratio form.

## Source correspondence

* `\label{Open square}` (Section 2.2): `integral_sum_abs_sub_sq_pi`.
* `\label{thm: Gini 2nd moment}`, and
  `\label{equ: h_c in Gini 2nd moments}` (Section 2.2): `giniXiTiltRatio0`, `giniXiTiltRatio1`,
  `giniXiTiltRatio2`, `expectation_sampleGini_sq`, `expectation_sampleGini_sq_ratio_form`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_14428

/-- Almost-everywhere non-negativity of a random variable transfers to its law. -/
private theorem ae_nonneg_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hLaw : ProbabilityTheory.HasLaw X μ ℙ)
    (hNonneg : ∀ᵐ ω ∂ℙ, 0 ≤ X ω) :
    ∀ᵐ x ∂μ, 0 ≤ x :=
  (hLaw.ae_iff (p := fun x : ℝ ↦ 0 ≤ x)
    (measurableSet_setOfPred.mp (measurableSet_Ici (a := (0 : ℝ))))).mp hNonneg

/-! ### Square Expansion of the Sample Gini Numerator -/

/-- Set of ordered off-diagonal pairs $(i, j) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,n$ with
$i \neq j$. -/
private def offDiagPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2

/-- Rewriting $\sum_i \sum_{j \neq i} |x_i - x_j|$ as a sum over `offDiagPairs n`. -/
private theorem sum_erase_eq_sum_offDiagPairs {n : ℕ} (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |x i - x j|) =
      ∑ p ∈ offDiagPairs n, |x p.1 - x p.2| := by
  classical
  have h1 : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.erase i, |x i - x j|) =
        ∑ j : Fin n, (if i ≠ j then |x i - x j| else 0) := fun i ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl
  simp only [h1, offDiagPairs]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

/-- Integrability of $|x_{i_1} - x_{i_2}| |x_{i_3} - x_{i_4}|$ under $\mu^{\otimes n}$ whenever
$\mu \in L^2$. -/
private theorem integrable_abs_sub_mul_abs_sub_pi {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL2 : MemLp id 2 μ) (i₁ i₂ i₃ i₄ : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ |x i₁ - x i₂| * |x i₃ - x i₄|)
      (Measure.pi fun _ : Fin n ↦ μ) := by
  have hCoord : ∀ i : Fin n, MemLp (fun x : Fin n → ℝ ↦ x i) 2 (Measure.pi fun _ : Fin n ↦ μ) :=
    fun i ↦ hL2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ) i)
  have hD₁ : MemLp (fun x : Fin n → ℝ ↦ |x i₁ - x i₂|) 2 (Measure.pi fun _ : Fin n ↦ μ) :=
    ((hCoord i₁).sub (hCoord i₂)).abs
  have hD₂ : MemLp (fun x : Fin n → ℝ ↦ |x i₃ - x i₄|) 2 (Measure.pi fun _ : Fin n ↦ μ) :=
    ((hCoord i₃).sub (hCoord i₄)).abs
  exact hD₁.integrable_mul hD₂

/-- Evaluating $\mathbb{E}_{\mu^{\otimes n}}[|X_a - X_b| |X_c - X_d|]$ when $\{a, b\} = \{c, d\}$
and $a \neq b$: it equals $\xi_2(\mu)$. -/
private theorem integral_abs_sub_mul_case2 {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b c d : Fin n} (hab : a ≠ b) (hset : ({a, b} : Finset (Fin n)) = {c, d}) :
    (∫ x : Fin n → ℝ, |x a - x b| * |x c - x d| ∂Measure.pi (fun _ : Fin n ↦ μ)) = giniXi2 μ := by
  have heq : (fun x : Fin n → ℝ ↦ |x a - x b| * |x c - x d|) =
      fun x ↦ |x a - x b| * |x a - x b| := by
    ext x
    have hc : c = a ∨ c = b := by
      have : c ∈ ({a, b} : Finset (Fin n)) := hset ▸ Finset.mem_insert_self c {d}
      simpa using this
    have hd : d = a ∨ d = b := by
      have : d ∈ ({a, b} : Finset (Fin n)) := hset ▸ by simp
      simpa using this
    have hcd : c ≠ d := by
      intro h
      rw [h, Finset.pair_eq_singleton] at hset
      have hcard := congrArg Finset.card hset
      rw [Finset.card_pair hab, Finset.card_singleton] at hcard
      omega
    rcases hc with hca | hcb <;> rcases hd with hda | hdb
    · exact absurd (hca.trans hda.symm) hcd
    · rw [hca, hdb]
    · rw [hcb, hda, abs_sub_comm (x b) (x a)]
    · exact absurd (hcb.trans hdb.symm) hcd
  let emb : Fin 2 ↪ Fin n := ⟨![a, b], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have hmp : MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ emb)
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin 2 ↦ μ) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) emb
  have hm : AEStronglyMeasurable (fun z : Fin 2 → ℝ ↦ |z 0 - z 1| * |z 0 - z 1|)
      (Measure.pi fun _ : Fin 2 ↦ μ) :=
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable
  have hcomp : (fun x : Fin n → ℝ ↦ |x a - x b| * |x a - x b|) =
      (fun z : Fin 2 → ℝ ↦ |z 0 - z 1| * |z 0 - z 1|) ∘ (fun x ↦ x ∘ emb) := by
    ext x
    simp only [Function.comp_apply, emb]
    rfl
  rw [heq, hcomp]
  change (∫ x, ((fun z : Fin 2 → ℝ ↦ |z 0 - z 1| * |z 0 - z 1|) ∘ (fun x ↦ x ∘ emb)) x
      ∂Measure.pi fun _ : Fin n ↦ μ) = _
  rw [giniXi2_def, hmp.hasLaw.integral_comp hm]

/-- Evaluating $\mathbb{E}_{\mu^{\otimes n}}[|X_a - X_b| |X_c - X_d|]$ when
$a \neq b$, $c \neq d$, and $|\{a, b\} \cap \{c, d\}| = 1$: it equals $\xi_1(\mu)$. -/
private theorem integral_abs_sub_mul_case1 {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (hcard : ({a, b} ∩ {c, d} : Finset (Fin n)).card = 1) :
    (∫ x : Fin n → ℝ, |x a - x b| * |x c - x d| ∂Measure.pi (fun _ : Fin n ↦ μ)) = giniXi1 μ := by
  classical
  have hinter : ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (∀ x : Fin n → ℝ, |x a - x b| * |x c - x d| = |x u - x v| * |x u - x w|) := by
    rw [Finset.card_eq_one] at hcard
    obtain ⟨u, hu⟩ := hcard
    have hu1 : u ∈ ({a, b} : Finset (Fin n)) :=
      (Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)).1
    have hu2 : u ∈ ({c, d} : Finset (Fin n)) :=
      (Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)).2
    have hneq_ab : ∃ v : Fin n, u ≠ v ∧ ({a, b} : Finset (Fin n)) = {u, v} := by
      rcases Finset.mem_insert.mp hu1 with rfl | h
      · exact ⟨b, hab, rfl⟩
      · obtain rfl : u = b := Finset.mem_singleton.mp h
        exact ⟨a, hab.symm, Finset.pair_comm a u⟩
    have hneq_cd : ∃ w : Fin n, u ≠ w ∧ ({c, d} : Finset (Fin n)) = {u, w} := by
      rcases Finset.mem_insert.mp hu2 with rfl | h
      · exact ⟨d, hcd, rfl⟩
      · obtain rfl : u = d := Finset.mem_singleton.mp h
        exact ⟨c, hcd.symm, Finset.pair_comm c u⟩
    obtain ⟨v, huv, hv_eq⟩ := hneq_ab
    obtain ⟨w, huw, hw_eq⟩ := hneq_cd
    have hvw : v ≠ w := by
      intro h
      rw [h] at hv_eq
      have hmem : w ∈ ({a, b} ∩ {c, d} : Finset (Fin n)) :=
        Finset.mem_inter.mpr ⟨hv_eq ▸ by simp, hw_eq ▸ by simp⟩
      rw [hu, Finset.mem_singleton] at hmem
      exact huw hmem.symm
    refine ⟨u, v, w, huv, huw, hvw, fun x ↦ ?_⟩
    have h1 : |x a - x b| = |x u - x v| := by
      rcases Finset.mem_insert.mp hu1 with h | h
      · rw [← h] at hv_eq ⊢
        have hb : b = v := by
          have : b ∈ ({u, v} : Finset (Fin n)) := hv_eq ▸ by simp
          rcases Finset.mem_insert.mp this with hb' | hb'
          · exact absurd (h.symm.trans hb'.symm) hab
          · exact Finset.mem_singleton.mp hb'
        rw [hb]
      · have hub : u = b := Finset.mem_singleton.mp h
        have ha : a = v := by
          have : a ∈ ({u, v} : Finset (Fin n)) := hv_eq ▸ by simp
          rcases Finset.mem_insert.mp this with ha' | ha'
          · exact absurd (ha'.trans hub) hab
          · exact Finset.mem_singleton.mp ha'
        rw [ha, ← hub, abs_sub_comm]
    have h2 : |x c - x d| = |x u - x w| := by
      rcases Finset.mem_insert.mp hu2 with h | h
      · rw [← h] at hw_eq ⊢
        have hd' : d = w := by
          have : d ∈ ({u, w} : Finset (Fin n)) := hw_eq ▸ by simp
          rcases Finset.mem_insert.mp this with hd'' | hd''
          · exact absurd (h.symm.trans hd''.symm) hcd
          · exact Finset.mem_singleton.mp hd''
        rw [hd']
      · have hud : u = d := Finset.mem_singleton.mp h
        have hc' : c = w := by
          have : c ∈ ({u, w} : Finset (Fin n)) := hw_eq ▸ by simp
          rcases Finset.mem_insert.mp this with hc'' | hc''
          · exact absurd (hc''.trans hud) hcd
          · exact Finset.mem_singleton.mp hc''
        rw [hc', ← hud, abs_sub_comm]
    rw [h1, h2]
  obtain ⟨u, v, w, huv, huw, hvw, hfun⟩ := hinter
  let emb : Fin 3 ↪ Fin n := ⟨![u, v, w], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have hmp : MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ emb)
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin 3 ↦ μ) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) emb
  have hm : AEStronglyMeasurable (fun z : Fin 3 → ℝ ↦ |z 0 - z 1| * |z 0 - z 2|)
      (Measure.pi fun _ : Fin 3 ↦ μ) :=
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable
  have heq : (fun x : Fin n → ℝ ↦ |x a - x b| * |x c - x d|) =
      (fun z : Fin 3 → ℝ ↦ |z 0 - z 1| * |z 0 - z 2|) ∘ (fun x ↦ x ∘ emb) := by
    ext x
    rw [hfun x]
    simp only [Function.comp_apply, emb]
    rfl
  rw [heq]
  change (∫ x, ((fun z : Fin 3 → ℝ ↦ |z 0 - z 1| * |z 0 - z 2|) ∘ (fun x ↦ x ∘ emb)) x
      ∂Measure.pi fun _ : Fin n ↦ μ) = _
  rw [giniXi1_def, hmp.hasLaw.integral_comp hm]

/-- Evaluating $\mathbb{E}_{\mu^{\otimes n}}[|X_a - X_b| |X_c - X_d|]$ when
$a \neq b$, $c \neq d$, and $\{a, b\} \cap \{c, d\} = \emptyset$: it equals $\xi_0(\mu)$. -/
private theorem integral_abs_sub_mul_case0 {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (hdisj : Disjoint ({a, b} : Finset (Fin n)) {c, d}) :
    (∫ x : Fin n → ℝ, |x a - x b| * |x c - x d| ∂Measure.pi (fun _ : Fin n ↦ μ)) = giniXi0 μ := by
  have hac : a ≠ c := fun h ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a {b}) (h ▸ Finset.mem_insert_self c {d})
  have had : a ≠ d := fun h ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a {b})
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  have hbc : b ≠ c := fun h ↦
    Finset.disjoint_left.mp hdisj
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self b)))
      (h ▸ Finset.mem_insert_self c {d})
  have hbd : b ≠ d := fun h ↦
    Finset.disjoint_left.mp hdisj
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self b)))
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  let emb : Fin 4 ↪ Fin n := ⟨![a, b, c, d], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have hmp : MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ emb)
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin 4 ↦ μ) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) emb
  have hm : AEStronglyMeasurable (fun z : Fin 4 → ℝ ↦ |z 0 - z 1| * |z 2 - z 3|)
      (Measure.pi fun _ : Fin 4 ↦ μ) :=
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable
  have heq : (fun x : Fin n → ℝ ↦ |x a - x b| * |x c - x d|) =
      (fun z : Fin 4 → ℝ ↦ |z 0 - z 1| * |z 2 - z 3|) ∘ (fun x ↦ x ∘ emb) := by
    ext x
    simp only [Function.comp_apply, emb]
    rfl
  rw [heq]
  change (∫ x, ((fun z : Fin 4 → ℝ ↦ |z 0 - z 1| * |z 2 - z 3|) ∘ (fun x ↦ x ∘ emb)) x
      ∂Measure.pi fun _ : Fin n ↦ μ) = _
  rw [giniXi0_def, hmp.hasLaw.integral_comp hm]

/-- Cardinality of `offDiagPairs n` equals $n(n - 1)$. -/
private theorem card_offDiagPairs (n : ℕ) : (offDiagPairs n).card = n * (n - 1) := by
  have hrow : ∀ i : Fin n, (Finset.univ.erase i).card = n - 1 := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hbij : (offDiagPairs n).card = ∑ i : Fin n, (Finset.univ.erase i).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun p hp ↦ by
        simp only [offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simpa [Finset.mem_sigma, Finset.mem_erase] using hp.symm)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h))
      (fun s hs ↦ ⟨(s.1, s.2), by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hs
        simpa [offDiagPairs, ne_comm] using hs.symm, rfl⟩)
  simpa [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hbij

/-- Counting the overlap-size-$2$ pairs in `offDiagPairs n × offDiagPairs n`. -/
private theorem card_overlap2 (n : ℕ) :
    ((offDiagPairs n ×ˢ offDiagPairs n).filter
        fun q : (Fin n × Fin n) × (Fin n × Fin n) ↦
          (({q.1.1, q.1.2} : Finset (Fin n)) ∩ {q.2.1, q.2.2}).card = 2).card =
      2 * n * (n - 1) := by
  classical
  set S2 := (offDiagPairs n ×ˢ offDiagPairs n).filter
    fun q : (Fin n × Fin n) × (Fin n × Fin n) ↦
      (({q.1.1, q.1.2} : Finset (Fin n)) ∩ {q.2.1, q.2.2}).card = 2
  have hmem_pair : ∀ q : (Fin n × Fin n) × (Fin n × Fin n),
      q ∈ S2 → q.2 = q.1 ∨ q.2 = q.1.swap := fun q hq ↦ by
    simp only [S2, Finset.mem_filter, Finset.mem_product] at hq
    have hq1 : q.1.1 ≠ q.1.2 := by simpa [offDiagPairs] using hq.1.1
    have hq2 : q.2.1 ≠ q.2.2 := by simpa [offDiagPairs] using hq.1.2
    have hsub1 : ({q.1.1, q.1.2} : Finset (Fin n)) = {q.2.1, q.2.2} := by
      have hs1 : ({q.1.1, q.1.2} ∩ {q.2.1, q.2.2} : Finset (Fin n)) = {q.1.1, q.1.2} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [hq.2, Finset.card_pair hq1])
      have hs2 : ({q.1.1, q.1.2} ∩ {q.2.1, q.2.2} : Finset (Fin n)) = {q.2.1, q.2.2} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [hq.2, Finset.card_pair hq2])
      exact hs1.symm.trans hs2
    have h21 : q.2.1 = q.1.1 ∨ q.2.1 = q.1.2 := by
      have : q.2.1 ∈ ({q.1.1, q.1.2} : Finset (Fin n)) := hsub1 ▸ by simp
      simpa using this
    have h22 : q.2.2 = q.1.1 ∨ q.2.2 = q.1.2 := by
      have : q.2.2 ∈ ({q.1.1, q.1.2} : Finset (Fin n)) := hsub1 ▸ by simp
      simpa using this
    rcases h21 with h21 | h21 <;> rcases h22 with h22 | h22
    · exact absurd (h21.trans h22.symm) hq2
    · left; exact Prod.ext h21 h22
    · right; exact Prod.ext h21 h22
    · exact absurd (h21.trans h22.symm) hq2
  have hbij2 : S2.card = (offDiagPairs n ×ˢ Finset.univ (α := Bool)).card := by
    refine Finset.card_bij
      (fun q _ ↦ (q.1, decide (q.2 = q.1)))
      (fun q hq ↦ by
        simp only [S2, Finset.mem_filter, Finset.mem_product] at hq
        simp [hq.1.1, em])
      (fun q₁ hq₁ q₂ hq₂ h ↦ ?_)
      (fun p hp ↦ ?_)
    · have h1 : q₁.1 = q₂.1 := (Prod.ext_iff.mp h).1
      have h2 : decide (q₁.2 = q₁.1) = decide (q₂.2 = q₂.1) := (Prod.ext_iff.mp h).2
      have hq1_ne : q₁.1.1 ≠ q₁.1.2 := by
        simp only [S2, Finset.mem_filter, Finset.mem_product, offDiagPairs, Finset.mem_univ,
          true_and] at hq₁
        exact hq₁.1.1
      have hq2_ne : q₂.1.1 ≠ q₂.1.2 := by
        simp only [S2, Finset.mem_filter, Finset.mem_product, offDiagPairs, Finset.mem_univ,
          true_and] at hq₂
        exact hq₂.1.1
      rcases hmem_pair q₁ hq₁ with hq1_eq | hq1_sw <;>
        rcases hmem_pair q₂ hq₂ with hq2_eq | hq2_sw
      · exact Prod.ext h1 (hq1_eq.trans (h1.trans hq2_eq.symm))
      · exfalso
        have hsw : q₂.2 ≠ q₂.1 := fun heq ↦
          hq2_ne (congrArg Prod.fst (hq2_sw.symm.trans heq)).symm
        simp [hq1_eq, hsw] at h2
      · exfalso
        have hsw : q₁.2 ≠ q₁.1 := fun heq ↦
          hq1_ne (congrArg Prod.fst (hq1_sw.symm.trans heq)).symm
        simp [hq2_eq, hsw] at h2
      · exact Prod.ext h1 (hq1_sw.trans ((congrArg Prod.swap h1).trans hq2_sw.symm))
    · simp only [Finset.mem_product, Finset.mem_univ, and_true] at hp
      have hp_ne : p.1.1 ≠ p.1.2 := by simpa [offDiagPairs] using hp
      cases hb : p.2
      · refine ⟨(p.1, p.1.swap), ?_, ?_⟩
        · have hsw_mem : p.1.swap ∈ offDiagPairs n := by
            simpa [offDiagPairs, ne_comm] using hp_ne
          have hset : ({p.1.1, p.1.2} ∩ {p.1.swap.1, p.1.swap.2} : Finset (Fin n)) =
              {p.1.1, p.1.2} := by
            ext u; simp [or_comm]
          simp only [S2, Finset.mem_filter, Finset.mem_product, hp, hsw_mem, and_self, true_and]
          rw [hset, Finset.card_pair hp_ne]
        · have hsw_ne : p.1.swap ≠ p.1 := fun heq ↦ hp_ne (congrArg Prod.fst heq).symm
          exact Prod.ext rfl (by simp [hsw_ne, hb])
      · refine ⟨(p.1, p.1), ?_, ?_⟩
        · simp only [S2, Finset.mem_filter, Finset.mem_product, hp, and_self, Finset.inter_self,
            Finset.card_pair hp_ne]
        · exact Prod.ext rfl (by simp [hb])
  rw [hbij2, Finset.card_product, card_offDiagPairs, Finset.card_univ, Fintype.card_bool]
  ring

/-- Counting the overlap-size-$0$ pairs in `offDiagPairs n × offDiagPairs n`. -/
private theorem card_overlap0 (n : ℕ) :
    ((offDiagPairs n ×ˢ offDiagPairs n).filter
        fun q : (Fin n × Fin n) × (Fin n × Fin n) ↦
          Disjoint ({q.1.1, q.1.2} : Finset (Fin n)) {q.2.1, q.2.2}).card =
      n * (n - 1) * (n - 2) * (n - 3) := by
  classical
  set S0 := (offDiagPairs n ×ˢ offDiagPairs n).filter
    fun q : (Fin n × Fin n) × (Fin n × Fin n) ↦
      Disjoint ({q.1.1, q.1.2} : Finset (Fin n)) {q.2.1, q.2.2}
  have hfib : ∀ p ∈ offDiagPairs n,
      ((offDiagPairs n).filter fun p' ↦ Disjoint ({p.1, p.2} : Finset (Fin n)) {p'.1, p'.2}).card =
        (n - 2) * (n - 3) := fun p hp ↦ by
    simp only [offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let R : Finset (Fin n) := (Finset.univ.erase p.1).erase p.2
    have hR_card : R.card = n - 2 := by
      have hp2_mem : p.2 ∈ Finset.univ.erase p.1 :=
        Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hp2_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
    let fset := (offDiagPairs n).filter fun p' ↦
      Disjoint ({p.1, p.2} : Finset (Fin n)) {p'.1, p'.2}
    have hbij : fset.card = (R.sigma fun c ↦ R.erase c).card :=
      Finset.card_bij (fun p' _ ↦ ⟨p'.1, p'.2⟩)
        (fun p' hp' ↦ by
          simp only [fset, offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
          have hdisj := hp'.2
          have h1 : p'.1 ∈ R := by
            simp only [R, Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨?_, ?_⟩
            · intro h
              exact Finset.disjoint_left.mp hdisj
                (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
                (Finset.mem_insert_self p'.1 {p'.2})
            · intro h
              exact Finset.disjoint_left.mp hdisj
                (h ▸ Finset.mem_insert_self p.1 {p.2})
                (Finset.mem_insert_self p'.1 {p'.2})
          have h2 : p'.2 ∈ R := by
            simp only [R, Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨?_, ?_⟩
            · intro h
              exact Finset.disjoint_left.mp hdisj
                (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
                (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self p'.2)))
            · intro h
              exact Finset.disjoint_left.mp hdisj
                (h ▸ Finset.mem_insert_self p.1 {p.2})
                (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self p'.2)))
          simp [h1, h2, hp'.1.symm])
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h))
        (fun s hs ↦ by
          simp only [Finset.mem_sigma, Finset.mem_erase, R, Finset.mem_univ, and_true] at hs
          refine ⟨(s.1, s.2), ?_, rfl⟩
          simp only [fset, offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.disjoint_left]
          refine ⟨hs.2.1.symm, fun u hu1 hu2 ↦ ?_⟩
          rcases Finset.mem_insert.mp hu2 with rfl | hu2'
          · rcases Finset.mem_insert.mp hu1 with h | h
            · exact hs.1.2 h
            · exact hs.1.1 (Finset.mem_singleton.mp h)
          · obtain rfl := Finset.mem_singleton.mp hu2'
            rcases Finset.mem_insert.mp hu1 with h | h
            · exact hs.2.2.2 h
            · exact hs.2.2.1 (Finset.mem_singleton.mp h))
    change fset.card = (n - 2) * (n - 3)
    rw [hbij, Finset.card_sigma]
    have hrow : ∀ c ∈ R, (R.erase c).card = n - 3 := fun c hc ↦ by
      rw [Finset.card_erase_of_mem hc, hR_card, Nat.sub_sub]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, hR_card]
  have hbij_S0 : S0.card = ((offDiagPairs n).sigma fun p ↦
      (offDiagPairs n).filter fun p' ↦ Disjoint ({p.1, p.2} : Finset (Fin n)) {p'.1, p'.2}).card :=
    Finset.card_bij (fun q _ ↦ ⟨q.1, q.2⟩)
      (fun q hq ↦ by
        simp only [S0, Finset.mem_filter, Finset.mem_product] at hq
        simp only [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨hq.1.1, hq.1.2, hq.2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h))
      (fun s hs ↦ ⟨(s.1, s.2), by
        simp only [Finset.mem_sigma, Finset.mem_filter] at hs
        simp only [S0, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩, rfl⟩)
  rw [hbij_S0, Finset.card_sigma, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
    card_offDiagPairs n]
  ring

/-- Counting the overlap-size-$1$ pairs in `offDiagPairs n × offDiagPairs n`. -/
private theorem card_overlap1 (n : ℕ) :
    ((offDiagPairs n ×ˢ offDiagPairs n).filter
        fun q : (Fin n × Fin n) × (Fin n × Fin n) ↦
          (({q.1.1, q.1.2} : Finset (Fin n)) ∩ {q.2.1, q.2.2}).card = 1).card =
      4 * n * (n - 1) * (n - 2) := by
  classical
  set U := offDiagPairs n ×ˢ offDiagPairs n
  set S2 := U.filter fun q : (Fin n × Fin n) × (Fin n × Fin n) ↦
    (({q.1.1, q.1.2} : Finset (Fin n)) ∩ {q.2.1, q.2.2}).card = 2
  set S1 := U.filter fun q : (Fin n × Fin n) × (Fin n × Fin n) ↦
    (({q.1.1, q.1.2} : Finset (Fin n)) ∩ {q.2.1, q.2.2}).card = 1
  set S0 := U.filter fun q : (Fin n × Fin n) × (Fin n × Fin n) ↦
    Disjoint ({q.1.1, q.1.2} : Finset (Fin n)) {q.2.1, q.2.2}
  have hU_card : U.card = n * (n - 1) * (n * (n - 1)) := by
    rw [Finset.card_product, card_offDiagPairs]
  have hpart : U = S2 ∪ (S1 ∪ S0) := by
    ext q
    simp only [U, S2, S1, S0, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      have hcard_le : (({q.1.1, q.1.2} : Finset (Fin n)) ∩ {q.2.1, q.2.2}).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_le_two
      rcases Nat.le_iff_lt_or_eq.mp hcard_le with hlt | h2
      · rcases Nat.lt_succ_iff.mp hlt |> Nat.le_iff_lt_or_eq.mp with hlt1 | h1
        · have h0 : (({q.1.1, q.1.2} : Finset (Fin n)) ∩ {q.2.1, q.2.2}).card = 0 := by omega
          exact Or.inr (Or.inr ⟨hq,
            Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)⟩)
        · exact Or.inr (Or.inl ⟨hq, h1⟩)
      · exact Or.inl ⟨hq, h2⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hdisj10 : Disjoint S1 S0 := Finset.disjoint_filter.mpr fun q _ h1 h0 ↦ by
    rw [Finset.disjoint_iff_inter_eq_empty.mp h0, Finset.card_empty] at h1
    omega
  have hdisj210 : Disjoint S2 (S1 ∪ S0) := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_filter.mpr fun q _ h2 h1 ↦ by omega,
     Finset.disjoint_filter.mpr fun q _ h2 h0 ↦ by
       rw [Finset.disjoint_iff_inter_eq_empty.mp h0, Finset.card_empty] at h2
       omega⟩
  have hsum_card := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj210, Finset.card_union_of_disjoint hdisj10,
    hU_card, card_overlap2 n, card_overlap0 n] at hsum_card
  rcases Nat.lt_trichotomy n 2 with hn2 | rfl | hn2
  · have h_empty : offDiagPairs n = ∅ := by
      ext p
      simp only [offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_ne_iff]
      omega
    have hS1_empty : S1 = ∅ := by simp [S1, U, h_empty]
    rw [hS1_empty, Finset.card_empty]
    rcases n with _ | m
    · simp
    · have : m = 0 := by omega
      subst this; simp
  · omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have h1 : k + 3 - 1 = k + 2 := by omega
    have h2 : k + 3 - 2 = k + 1 := by omega
    have h3 : k + 3 - 3 = k := by omega
    rw [h1, h2, h3] at hsum_card
    rw [h1, h2]
    nlinarith

/-- **Square expansion of the sample Gini numerator under an i.i.d. product measure:** for $n \ge 2$
and square-integrable probability law $\mu$,
$$\mathbb{E}_{\mu^{\otimes n}}\!\left[\left(\sum_{i \neq j} |X_i - X_j|\right)^2\right] =
  2 n(n - 1)\,\xi_2(\mu) + 4 n(n - 1)(n - 2)\,\xi_1(\mu) +
  n(n - 1)(n - 2)(n - 3)\,\xi_0(\mu).$$ -/
theorem integral_sum_abs_sub_sq_pi
    {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL2 : MemLp id 2 μ) :
    (∫ x : Fin n → ℝ,
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |x i - x j|) ^ 2
        ∂Measure.pi (fun _ : Fin n ↦ μ)) =
      2 * (n : ℝ) * ((n : ℝ) - 1) * giniXi2 μ +
        4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * giniXi1 μ +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * giniXi0 μ := by
  classical
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let U : Finset ((Fin n × Fin n) × (Fin n × Fin n)) := offDiagPairs n ×ˢ offDiagPairs n
  let f : ((Fin n × Fin n) × (Fin n × Fin n)) → (Fin n → ℝ) → ℝ :=
    fun q x ↦ |x q.1.1 - x q.1.2| * |x q.2.1 - x q.2.2|
  have hsq_eq : (fun x : Fin n → ℝ ↦
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |x i - x j|) ^ 2) =
      fun x ↦ ∑ q ∈ U, f q x := by
    ext x
    rw [sum_erase_eq_sum_offDiagPairs, sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hf_int : ∀ q ∈ U, Integrable (f q) P := fun q _ ↦
    integrable_abs_sub_mul_abs_sub_pi hL2 q.1.1 q.1.2 q.2.1 q.2.2
  rw [hsq_eq, integral_finsetSum U hf_int]
  let S2 := U.filter fun q : (Fin n × Fin n) × (Fin n × Fin n) ↦
    (({q.1.1, q.1.2} : Finset (Fin n)) ∩ {q.2.1, q.2.2}).card = 2
  let S1 := U.filter fun q : (Fin n × Fin n) × (Fin n × Fin n) ↦
    (({q.1.1, q.1.2} : Finset (Fin n)) ∩ {q.2.1, q.2.2}).card = 1
  let S0 := U.filter fun q : (Fin n × Fin n) × (Fin n × Fin n) ↦
    Disjoint ({q.1.1, q.1.2} : Finset (Fin n)) {q.2.1, q.2.2}
  have hpart : U = S2 ∪ (S1 ∪ S0) := by
    ext q
    simp only [U, S2, S1, S0, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      have hle : (({q.1.1, q.1.2} : Finset (Fin n)) ∩ {q.2.1, q.2.2}).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_le_two
      rcases Nat.le_iff_lt_or_eq.mp hle with hlt | h2
      · rcases Nat.lt_succ_iff.mp hlt |> Nat.le_iff_lt_or_eq.mp with hlt1 | h1
        · have h0 : (({q.1.1, q.1.2} : Finset (Fin n)) ∩ {q.2.1, q.2.2}).card = 0 := by omega
          exact Or.inr (Or.inr ⟨hq,
            Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)⟩)
        · exact Or.inr (Or.inl ⟨hq, h1⟩)
      · exact Or.inl ⟨hq, h2⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hdisj10 : Disjoint S1 S0 := Finset.disjoint_filter.mpr fun q _ h1 h0 ↦ by
    rw [Finset.disjoint_iff_inter_eq_empty.mp h0, Finset.card_empty] at h1; omega
  have hdisj210 : Disjoint S2 (S1 ∪ S0) := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_filter.mpr fun q _ h2 h1 ↦ by omega,
     Finset.disjoint_filter.mpr fun q _ h2 h0 ↦ by
       rw [Finset.disjoint_iff_inter_eq_empty.mp h0, Finset.card_empty] at h2; omega⟩
  rw [hpart, Finset.sum_union hdisj210, Finset.sum_union hdisj10]
  have hterm2 : ∀ q ∈ S2, (∫ x, f q x ∂P) = giniXi2 μ := fun q hq ↦ by
    simp only [S2, U, Finset.mem_filter, Finset.mem_product] at hq
    have hq1 : q.1.1 ≠ q.1.2 := by simpa [offDiagPairs] using hq.1.1
    have hq2 : q.2.1 ≠ q.2.2 := by simpa [offDiagPairs] using hq.1.2
    have hset : ({q.1.1, q.1.2} : Finset (Fin n)) = {q.2.1, q.2.2} := by
      have hs1 : ({q.1.1, q.1.2} ∩ {q.2.1, q.2.2} : Finset (Fin n)) = {q.1.1, q.1.2} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [hq.2, Finset.card_pair hq1])
      have hs2 : ({q.1.1, q.1.2} ∩ {q.2.1, q.2.2} : Finset (Fin n)) = {q.2.1, q.2.2} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [hq.2, Finset.card_pair hq2])
      exact hs1.symm.trans hs2
    exact integral_abs_sub_mul_case2 hq1 hset
  have hterm1 : ∀ q ∈ S1, (∫ x, f q x ∂P) = giniXi1 μ := fun q hq ↦ by
    simp only [S1, U, Finset.mem_filter, Finset.mem_product] at hq
    have hq1 : q.1.1 ≠ q.1.2 := by simpa [offDiagPairs] using hq.1.1
    have hq2 : q.2.1 ≠ q.2.2 := by simpa [offDiagPairs] using hq.1.2
    exact integral_abs_sub_mul_case1 hq1 hq2 hq.2
  have hterm0 : ∀ q ∈ S0, (∫ x, f q x ∂P) = giniXi0 μ := fun q hq ↦ by
    simp only [S0, U, Finset.mem_filter, Finset.mem_product] at hq
    have hq1 : q.1.1 ≠ q.1.2 := by simpa [offDiagPairs] using hq.1.1
    have hq2 : q.2.1 ≠ q.2.2 := by simpa [offDiagPairs] using hq.1.2
    exact integral_abs_sub_mul_case0 hq1 hq2 hq.2
  rw [Finset.sum_congr rfl hterm2, Finset.sum_congr rfl hterm1, Finset.sum_congr rfl hterm0,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
    card_overlap2 n, card_overlap1 n, card_overlap0 n]
  have hcast2 : ((2 * n * (n - 1) : ℕ) : ℝ) = 2 * (n : ℝ) * ((n : ℝ) - 1) := by
    simp [Nat.cast_sub (by omega : 1 ≤ n), mul_assoc]
  have hcast1 : ((4 * n * (n - 1) * (n - 2) : ℕ) : ℝ) =
      4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    simp [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn, mul_assoc]
  have hcast0 : ((n * (n - 1) * (n - 2) * (n - 3) : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    rcases le_or_gt 3 n with hn3 | hn3
    · simp [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn, Nat.cast_sub hn3, mul_assoc]
    · have hn_eq : n = 2 := by omega
      subst hn_eq
      norm_num
  rw [hcast2, hcast1, hcast0]
  ring

/-! ### Second Moment of the Sample Gini Coefficient -/

/-- The exponentially tilted overlap ratio
$h_0(\lambda) = \xi_0(\mu^{(\lambda)}) / \xi_0(\mu)$. -/
noncomputable def giniXiTiltRatio0 (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  giniXi0 (expTilt μ lam) / giniXi0 μ

/-- Definitional unfolding equation for `giniXiTiltRatio0`. -/
theorem giniXiTiltRatio0_def (μ : Measure ℝ) (lam : ℝ) :
    giniXiTiltRatio0 μ lam = giniXi0 (expTilt μ lam) / giniXi0 μ := by rfl

/-- The exponentially tilted overlap ratio
$h_1(\lambda) = \xi_1(\mu^{(\lambda)}) / \xi_1(\mu)$. -/
noncomputable def giniXiTiltRatio1 (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  giniXi1 (expTilt μ lam) / giniXi1 μ

/-- Definitional unfolding equation for `giniXiTiltRatio1`. -/
theorem giniXiTiltRatio1_def (μ : Measure ℝ) (lam : ℝ) :
    giniXiTiltRatio1 μ lam = giniXi1 (expTilt μ lam) / giniXi1 μ := by rfl

/-- The exponentially tilted overlap ratio
$h_2(\lambda) = \xi_2(\mu^{(\lambda)}) / \xi_2(\mu)$. -/
noncomputable def giniXiTiltRatio2 (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  giniXi2 (expTilt μ lam) / giniXi2 μ

/-- Definitional unfolding equation for `giniXiTiltRatio2`. -/
theorem giniXiTiltRatio2_def (μ : Measure ℝ) (lam : ℝ) :
    giniXiTiltRatio2 μ lam = giniXi2 (expTilt μ lam) / giniXi2 μ := by rfl

/-- Auxiliary lemma: `giniNumerator x ^ 2` equals
`(4 * (n - 1)^2)⁻¹ * (∑ i ≠ j |x i - x j|)^2`. -/
private theorem giniNumerator_sq_eq {n : ℕ} (x : Fin n → ℝ) :
    giniNumerator x ^ 2 =
      (4 * ((n : ℝ) - 1) ^ 2)⁻¹ *
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |x i - x j|) ^ 2 := by
  rw [giniNumerator_def, mul_pow, inv_pow]
  congr 2
  ring

/-- Continuity of `sampleSum` on $\mathbb{R}^k$. -/
private theorem continuous_sampleSum {k : ℕ} : Continuous (sampleSum (n := k)) := by
  change Continuous fun x : Fin k → ℝ ↦ sampleSum x
  simp_rw [sampleSum_def]
  fun_prop

/-- Auxiliary measurability of $\lambda \mapsto \xi_0(\mu^{(\lambda)})$ on $(0, \infty)$ for a
probability measure $\mu$ supported on $[0, \infty)$. -/
private theorem aemeasurable_giniXi0_expTilt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    AEMeasurable (fun lam : ℝ ↦ giniXi0 (expTilt μ lam)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have heq : Set.EqOn (fun lam : ℝ ↦ giniXi0 (expTilt μ lam))
      (fun lam : ℝ ↦ (laplaceTransform μ lam ^ 4)⁻¹ *
        ∫ z : Fin 4 → ℝ, (|z 0 - z 1| * |z 2 - z 3|) *
          Real.exp (-lam * sampleSum z) ∂Measure.pi (fun _ : Fin 4 ↦ μ))
      (Set.Ioi (0 : ℝ)) := fun lam hlam ↦ by
    have hlam_pos : 0 < lam := mem_Ioi.mp hlam
    have hLpos : 0 < laplaceTransform μ lam := laplaceTransform_pos hμ hlam_pos.le
    have hpi := prod_laplaceTransform_mul_integral_jointExpTilt (n := 4)
      (μ := fun _ : Fin 4 ↦ μ) (fun _ ↦ hμ) hlam_pos.le
      (fun z : Fin 4 → ℝ ↦ |z 0 - z 1| * |z 2 - z 3|)
    rw [Finset.prod_const, Finset.card_fin, jointExpTilt_const, ← giniXi0_def] at hpi
    dsimp only
    rw [← hpi, inv_mul_cancel_left₀ (pow_ne_zero 4 hLpos.ne')]
  have hmeas_num : Measurable (fun lam : ℝ ↦
      ∫ z : Fin 4 → ℝ, (|z 0 - z 1| * |z 2 - z 3|) *
        Real.exp (-lam * sampleSum z) ∂Measure.pi (fun _ : Fin 4 ↦ μ)) := by
    have hs : StronglyMeasurable fun p : ℝ × (Fin 4 → ℝ) ↦
        (|p.2 0 - p.2 1| * |p.2 2 - p.2 3|) * Real.exp (-p.1 * sampleSum p.2) :=
      ((Continuous.mul
        ((continuous_abs.comp (((continuous_apply 0).comp continuous_snd).sub
          ((continuous_apply 1).comp continuous_snd))))
        ((continuous_abs.comp (((continuous_apply 2).comp continuous_snd).sub
          ((continuous_apply 3).comp continuous_snd))))).mul
        (Real.continuous_exp.comp (continuous_fst.neg.mul
          (continuous_sampleSum.comp continuous_snd)))).stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_right'
      (ν := Measure.pi fun _ : Fin 4 ↦ μ) hs).measurable
  have hmeas_full : Measurable fun lam : ℝ ↦
      (laplaceTransform μ lam ^ 4)⁻¹ *
        ∫ z : Fin 4 → ℝ, (|z 0 - z 1| * |z 2 - z 3|) *
          Real.exp (-lam * sampleSum z) ∂Measure.pi (fun _ : Fin 4 ↦ μ) :=
    ((measurable_laplaceTransform μ).pow_const 4).inv.mul hmeas_num
  exact hmeas_full.aemeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
    (heq hx).symm)

/-- Auxiliary measurability of $\lambda \mapsto \xi_1(\mu^{(\lambda)})$ on $(0, \infty)$ for a
probability measure $\mu$ supported on $[0, \infty)$. -/
private theorem aemeasurable_giniXi1_expTilt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    AEMeasurable (fun lam : ℝ ↦ giniXi1 (expTilt μ lam)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have heq : Set.EqOn (fun lam : ℝ ↦ giniXi1 (expTilt μ lam))
      (fun lam : ℝ ↦ (laplaceTransform μ lam ^ 3)⁻¹ *
        ∫ z : Fin 3 → ℝ, (|z 0 - z 1| * |z 0 - z 2|) *
          Real.exp (-lam * sampleSum z) ∂Measure.pi (fun _ : Fin 3 ↦ μ))
      (Set.Ioi (0 : ℝ)) := fun lam hlam ↦ by
    have hlam_pos : 0 < lam := mem_Ioi.mp hlam
    have hLpos : 0 < laplaceTransform μ lam := laplaceTransform_pos hμ hlam_pos.le
    have hpi := prod_laplaceTransform_mul_integral_jointExpTilt (n := 3)
      (μ := fun _ : Fin 3 ↦ μ) (fun _ ↦ hμ) hlam_pos.le
      (fun z : Fin 3 → ℝ ↦ |z 0 - z 1| * |z 0 - z 2|)
    rw [Finset.prod_const, Finset.card_fin, jointExpTilt_const, ← giniXi1_def] at hpi
    dsimp only
    rw [← hpi, inv_mul_cancel_left₀ (pow_ne_zero 3 hLpos.ne')]
  have hmeas_num : Measurable (fun lam : ℝ ↦
      ∫ z : Fin 3 → ℝ, (|z 0 - z 1| * |z 0 - z 2|) *
        Real.exp (-lam * sampleSum z) ∂Measure.pi (fun _ : Fin 3 ↦ μ)) := by
    have hs : StronglyMeasurable fun p : ℝ × (Fin 3 → ℝ) ↦
        (|p.2 0 - p.2 1| * |p.2 0 - p.2 2|) * Real.exp (-p.1 * sampleSum p.2) :=
      ((Continuous.mul
        ((continuous_abs.comp (((continuous_apply 0).comp continuous_snd).sub
          ((continuous_apply 1).comp continuous_snd))))
        ((continuous_abs.comp (((continuous_apply 0).comp continuous_snd).sub
          ((continuous_apply 2).comp continuous_snd))))).mul
        (Real.continuous_exp.comp (continuous_fst.neg.mul
          (continuous_sampleSum.comp continuous_snd)))).stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_right'
      (ν := Measure.pi fun _ : Fin 3 ↦ μ) hs).measurable
  have hmeas_full : Measurable fun lam : ℝ ↦
      (laplaceTransform μ lam ^ 3)⁻¹ *
        ∫ z : Fin 3 → ℝ, (|z 0 - z 1| * |z 0 - z 2|) *
          Real.exp (-lam * sampleSum z) ∂Measure.pi (fun _ : Fin 3 ↦ μ) :=
    ((measurable_laplaceTransform μ).pow_const 3).inv.mul hmeas_num
  exact hmeas_full.aemeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
    (heq hx).symm)

/-- Auxiliary measurability of $\lambda \mapsto \xi_2(\mu^{(\lambda)})$ on $(0, \infty)$ for a
probability measure $\mu$ supported on $[0, \infty)$. -/
private theorem aemeasurable_giniXi2_expTilt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    AEMeasurable (fun lam : ℝ ↦ giniXi2 (expTilt μ lam)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have heq : Set.EqOn (fun lam : ℝ ↦ giniXi2 (expTilt μ lam))
      (fun lam : ℝ ↦ (laplaceTransform μ lam ^ 2)⁻¹ *
        ∫ z : Fin 2 → ℝ, (|z 0 - z 1| * |z 0 - z 1|) *
          Real.exp (-lam * sampleSum z) ∂Measure.pi (fun _ : Fin 2 ↦ μ))
      (Set.Ioi (0 : ℝ)) := fun lam hlam ↦ by
    have hlam_pos : 0 < lam := mem_Ioi.mp hlam
    have hLpos : 0 < laplaceTransform μ lam := laplaceTransform_pos hμ hlam_pos.le
    have hpi := prod_laplaceTransform_mul_integral_jointExpTilt (n := 2)
      (μ := fun _ : Fin 2 ↦ μ) (fun _ ↦ hμ) hlam_pos.le
      (fun z : Fin 2 → ℝ ↦ |z 0 - z 1| * |z 0 - z 1|)
    rw [Finset.prod_const, Finset.card_fin, jointExpTilt_const, ← giniXi2_def] at hpi
    dsimp only
    rw [← hpi, inv_mul_cancel_left₀ (pow_ne_zero 2 hLpos.ne')]
  have hmeas_num : Measurable (fun lam : ℝ ↦
      ∫ z : Fin 2 → ℝ, (|z 0 - z 1| * |z 0 - z 1|) *
        Real.exp (-lam * sampleSum z) ∂Measure.pi (fun _ : Fin 2 ↦ μ)) := by
    have hs : StronglyMeasurable fun p : ℝ × (Fin 2 → ℝ) ↦
        (|p.2 0 - p.2 1| * |p.2 0 - p.2 1|) * Real.exp (-p.1 * sampleSum p.2) :=
      ((Continuous.mul
        ((continuous_abs.comp (((continuous_apply 0).comp continuous_snd).sub
          ((continuous_apply 1).comp continuous_snd))))
        ((continuous_abs.comp (((continuous_apply 0).comp continuous_snd).sub
          ((continuous_apply 1).comp continuous_snd))))).mul
        (Real.continuous_exp.comp (continuous_fst.neg.mul
          (continuous_sampleSum.comp continuous_snd)))).stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_right'
      (ν := Measure.pi fun _ : Fin 2 ↦ μ) hs).measurable
  have hmeas_full : Measurable fun lam : ℝ ↦
      (laplaceTransform μ lam ^ 2)⁻¹ *
        ∫ z : Fin 2 → ℝ, (|z 0 - z 1| * |z 0 - z 1|) *
          Real.exp (-lam * sampleSum z) ∂Measure.pi (fun _ : Fin 2 ↦ μ) :=
    ((measurable_laplaceTransform μ).pow_const 2).inv.mul hmeas_num
  exact hmeas_full.aemeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
    (heq hx).symm)

/-- **Second moment of the sample Gini coefficient (tilted overlap form).** For i.i.d. non-negative
observations $X_1, \dots, X_n$ ($n \ge 2$) with common law $\mu$,
$$\mathbb{E}[\widehat{G}(\mathbf{X})^2] = \frac{1}{4(n - 1)^2} \int_0^\infty \lambda \bigl[
  2n(n - 1)\,\xi_2(\mu^{(\lambda)}) + 4n(n - 1)(n - 2)\,\xi_1(\mu^{(\lambda)}) +
  n(n - 1)(n - 2)(n - 3)\,\xi_0(\mu^{(\lambda)})\bigr] L_\mu(\lambda)^n\,d\lambda +
  r^2 \mathbb{P}(X_1 = 0)^n.$$ -/
theorem expectation_sampleGini_sq
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {μ : Measure ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ ℙ)
    (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω) :
    ∫ ω, sampleGini r (fun i ↦ X i ω) ^ 2 ∂ℙ =
      (4 * ((n : ℝ) - 1) ^ 2)⁻¹ *
        (∫ lam in Set.Ioi (0 : ℝ),
          lam *
            (2 * (n : ℝ) * ((n : ℝ) - 1) * giniXi2 (expTilt μ lam) +
              4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * giniXi1 (expTilt μ lam) +
              (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
                giniXi0 (expTilt μ lam)) *
            laplaceTransform μ lam ^ n) +
        r ^ 2 * ℙ.real {ω | X ⟨0, by omega⟩ ω = 0} ^ n := by
  have hn_pos : 0 < n := by omega
  let _ : IsProbabilityMeasure μ := (hLaw ⟨0, hn_pos⟩).isProbabilityMeasure_iff.mp ‹_›
  have hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x := ae_nonneg_of_hasLaw (hLaw ⟨0, hn_pos⟩) (hNonneg ⟨0, hn_pos⟩)
  have hGamma2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hsq_eq : (fun ω ↦ sampleGini r (fun i ↦ X i ω) ^ 2) =ᵐ[ℙ]
      fun ω ↦ selfNormStat (fun y ↦ giniNumerator y ^ 2) 2 (r ^ 2) (fun i ↦ X i ω) := by
    filter_upwards [ae_all_iff.mpr hNonneg] with ω hω
    rw [sampleGini_def, selfNormStat_pow giniNumerator 1 r one_le_two hω, one_mul,
      Nat.cast_ofNat]
  have hT_meas : Measurable (fun y : Fin n → ℝ ↦ giniNumerator y ^ 2) :=
    measurable_giniNumerator.pow_const 2
  have hT_zero : giniNumerator (0 : Fin n → ℝ) ^ 2 = 0 := by
    rw [giniNumerator_zero, sq, zero_mul]
  have hInt : Integrable (fun ω ↦ selfNormStat (fun y ↦ giniNumerator y ^ 2) 2 (r ^ 2)
      (fun i ↦ X i ω)) ℙ :=
    (integrable_sampleGini_sq hn r (fun i ↦ (hLaw i).aemeasurable) hNonneg).congr hsq_eq
  rw [integral_congr_ae hsq_eq, expectation_selfNormStat_iid hn_pos (r ^ 2) hIndep hLaw hNonneg
    hT_meas hT_zero two_pos hInt, hGamma2, inv_one, one_mul]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  have hlam_pos : 0 < lam := mem_Ioi.mp hlam
  let _ : IsProbabilityMeasure (expTilt μ lam) := isProbabilityMeasure_expTilt hμ_nn hlam_pos.le
  have hL2_tilt : MemLp id 2 (expTilt μ lam) := memLp_two_id_expTilt hμ_nn hlam_pos
  have hpow : lam ^ ((2 : ℝ) - 1) = lam := by norm_num
  have hnum_int :
      (∫ x : Fin n → ℝ, giniNumerator x ^ 2 ∂Measure.pi (fun _ : Fin n ↦ expTilt μ lam)) =
        (4 * ((n : ℝ) - 1) ^ 2)⁻¹ *
          (2 * (n : ℝ) * ((n : ℝ) - 1) * giniXi2 (expTilt μ lam) +
            4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * giniXi1 (expTilt μ lam) +
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
              giniXi0 (expTilt μ lam)) := by
    simp_rw [giniNumerator_sq_eq, integral_const_mul]
    rw [integral_sum_abs_sub_sq_pi hn hL2_tilt]
  rw [hpow, hnum_int]
  ring

/-- **Second moment of the sample Gini coefficient (overlap-ratio form).** For i.i.d.
square-integrable non-negative observations $X_1, \dots, X_n$ ($n \ge 2$) whose common law $\mu$ has
non-zero variance,
$$\mathbb{E}[\widehat{G}(\mathbf{X})^2] =
  \frac{n\,\xi_2(\mu)}{2(n - 1)} \int_0^\infty \lambda\,h_2(\lambda)\,L_\mu(\lambda)^n\,d\lambda +
  \frac{n(n - 2)}{n - 1}\,\xi_1(\mu) \int_0^\infty \lambda\,h_1(\lambda)\,L_\mu(\lambda)^n\,d\lambda
  + \frac{n(n - 2)(n - 3)}{4(n - 1)}\,\xi_0(\mu)
    \int_0^\infty \lambda\,h_0(\lambda)\,L_\mu(\lambda)^n\,d\lambda +
  r^2 \mathbb{P}(X_1 = 0)^n,$$
where $h_k(\lambda) = \xi_k(\mu^{(\lambda)}) / \xi_k(\mu)$ for $k = 0, 1, 2$. -/
theorem expectation_sampleGini_sq_ratio_form
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {μ : Measure ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ ℙ)
    (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω)
    (hL2 : MemLp (X ⟨0, by omega⟩) 2 ℙ)
    (hVar : ProbabilityTheory.variance id μ ≠ 0) :
    ∫ ω, sampleGini r (fun i ↦ X i ω) ^ 2 ∂ℙ =
      (n : ℝ) * giniXi2 μ / (2 * ((n : ℝ) - 1)) *
        (∫ lam in Set.Ioi (0 : ℝ),
          lam * giniXiTiltRatio2 μ lam * laplaceTransform μ lam ^ n) +
      (n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) - 1) * giniXi1 μ *
        (∫ lam in Set.Ioi (0 : ℝ),
          lam * giniXiTiltRatio1 μ lam * laplaceTransform μ lam ^ n) +
      (n : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / (4 * ((n : ℝ) - 1)) * giniXi0 μ *
        (∫ lam in Set.Ioi (0 : ℝ),
          lam * giniXiTiltRatio0 μ lam * laplaceTransform μ lam ^ n) +
      r ^ 2 * ℙ.real {ω | X ⟨0, by omega⟩ ω = 0} ^ n := by
  have hn_pos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let _ : IsProbabilityMeasure μ := (hLaw i₀).isProbabilityMeasure_iff.mp ‹_›
  have hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x := ae_nonneg_of_hasLaw (hLaw i₀) (hNonneg i₀)
  have hL2_μ : MemLp id 2 μ := by
    rw [← (hLaw i₀).map_eq, memLp_map_measure_iff aestronglyMeasurable_id (hLaw i₀).aemeasurable]
    exact hL2
  have hXi2_pos : 0 < giniXi2 μ := giniXi2_pos_of_variance_ne_zero hL2_μ hVar
  have hXi1_pos : 0 < giniXi1 μ := giniXi1_pos_of_variance_ne_zero hL2_μ hVar
  have hXi0_pos : 0 < giniXi0 μ := giniXi0_pos_of_variance_ne_zero hL2_μ hVar
  have hT_meas : Measurable (fun y : Fin n → ℝ ↦ giniNumerator y ^ 2) :=
    measurable_giniNumerator.pow_const 2
  have hT_zero : giniNumerator (0 : Fin n → ℝ) ^ 2 = 0 := by
    rw [giniNumerator_zero, sq, zero_mul]
  have hsq_eq : (fun ω ↦ sampleGini r (fun i ↦ X i ω) ^ 2) =ᵐ[ℙ]
      fun ω ↦ selfNormStat (fun y ↦ giniNumerator y ^ 2) 2 (r ^ 2) (fun i ↦ X i ω) := by
    filter_upwards [ae_all_iff.mpr hNonneg] with ω hω
    rw [sampleGini_def, selfNormStat_pow giniNumerator 1 r one_le_two hω, one_mul,
      Nat.cast_ofNat]
  have hInt : Integrable (fun ω ↦ selfNormStat (fun y ↦ giniNumerator y ^ 2) 2 (r ^ 2)
      (fun i ↦ X i ω)) ℙ :=
    (integrable_sampleGini_sq hn r (fun i ↦ (hLaw i).aemeasurable) hNonneg).congr hsq_eq
  have hKernel := integrableOn_selfNormStat_tiltKernel_iid (r ^ 2) hIndep hLaw hNonneg
    hT_meas hT_zero two_pos hInt
  have hFull_int : IntegrableOn
      (fun lam : ℝ ↦ lam *
        (2 * (n : ℝ) * ((n : ℝ) - 1) * giniXi2 (expTilt μ lam) +
          4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * giniXi1 (expTilt μ lam) +
          (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
            giniXi0 (expTilt μ lam)) *
        laplaceTransform μ lam ^ n)
      (Set.Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun (Integrable.const_mul hKernel (4 * ((n : ℝ) - 1) ^ 2))
      (fun lam hlam ↦ ?_) measurableSet_Ioi
    have hlam_pos : 0 < lam := mem_Ioi.mp hlam
    let _ : IsProbabilityMeasure (expTilt μ lam) := isProbabilityMeasure_expTilt hμ_nn hlam_pos.le
    have hL2_tilt : MemLp id 2 (expTilt μ lam) := memLp_two_id_expTilt hμ_nn hlam_pos
    have hpow : lam ^ ((2 : ℝ) - 1) = lam := by norm_num
    have hnum_int :
        (∫ x : Fin n → ℝ, giniNumerator x ^ 2 ∂Measure.pi (fun _ : Fin n ↦ expTilt μ lam)) =
          (4 * ((n : ℝ) - 1) ^ 2)⁻¹ *
            (2 * (n : ℝ) * ((n : ℝ) - 1) * giniXi2 (expTilt μ lam) +
              4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * giniXi1 (expTilt μ lam) +
              (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
                giniXi0 (expTilt μ lam)) := by
      simp_rw [giniNumerator_sq_eq, integral_const_mul]
      rw [integral_sum_abs_sub_sq_pi hn hL2_tilt]
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
    rw [hpow, hnum_int]
    field_simp [hn1_ne]
  let c2 : ℝ := 2 * (n : ℝ) * ((n : ℝ) - 1)
  let c1 : ℝ := 4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)
  let c0 : ℝ := (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)
  have hn2_real : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hc2_pos : 0 < c2 := by dsimp only [c2]; nlinarith
  have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; nlinarith
  have hc0_nn : 0 ≤ c0 := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · dsimp only [c0]; norm_num
    · have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn3
      dsimp only [c0]; nlinarith
  have hI2 : IntegrableOn
      (fun lam : ℝ ↦ lam * (c2 * giniXi2 (expTilt μ lam)) * laplaceTransform μ lam ^ n)
      (Set.Ioi (0 : ℝ)) := by
    refine hFull_int.mono' ?_ ?_
    · exact (((measurable_id.aemeasurable.mul
        ((aemeasurable_giniXi2_expTilt hμ_nn).const_mul c2)).mul
        ((measurable_laplaceTransform μ).pow_const n).aemeasurable)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam ↦ ?_
      have hlam_pos : 0 < lam := mem_Ioi.mp hlam
      have hL_nn : 0 ≤ laplaceTransform μ lam := (laplaceTransform_pos hμ_nn hlam_pos.le).le
      have h2_nn : 0 ≤ giniXi2 (expTilt μ lam) := giniXi2_nonneg _
      have h1_nn : 0 ≤ giniXi1 (expTilt μ lam) := giniXi1_nonneg _
      have h0_nn : 0 ≤ giniXi0 (expTilt μ lam) := giniXi0_nonneg _
      have h_lhs : 0 ≤ lam * (c2 * giniXi2 (expTilt μ lam)) * laplaceTransform μ lam ^ n :=
        mul_nonneg (mul_nonneg hlam_pos.le (mul_nonneg hc2_pos.le h2_nn)) (pow_nonneg hL_nn n)
      rw [Real.norm_of_nonneg h_lhs]
      have hle : c2 * giniXi2 (expTilt μ lam) ≤
          2 * (n : ℝ) * ((n : ℝ) - 1) * giniXi2 (expTilt μ lam) +
            4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * giniXi1 (expTilt μ lam) +
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * giniXi0 (expTilt μ lam) := by
        have hadd1 := mul_nonneg hc1_nn h1_nn
        have hadd0 := mul_nonneg hc0_nn h0_nn
        dsimp only [c2, c1, c0] at *
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hlam_pos.le)
        (pow_nonneg hL_nn n)
  have hI1 : IntegrableOn
      (fun lam : ℝ ↦ lam * (c1 * giniXi1 (expTilt μ lam)) * laplaceTransform μ lam ^ n)
      (Set.Ioi (0 : ℝ)) := by
    refine hFull_int.mono' ?_ ?_
    · exact (((measurable_id.aemeasurable.mul
        ((aemeasurable_giniXi1_expTilt hμ_nn).const_mul c1)).mul
        ((measurable_laplaceTransform μ).pow_const n).aemeasurable)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam ↦ ?_
      have hlam_pos : 0 < lam := mem_Ioi.mp hlam
      have hL_nn : 0 ≤ laplaceTransform μ lam := (laplaceTransform_pos hμ_nn hlam_pos.le).le
      have h2_nn : 0 ≤ giniXi2 (expTilt μ lam) := giniXi2_nonneg _
      have h1_nn : 0 ≤ giniXi1 (expTilt μ lam) := giniXi1_nonneg _
      have h0_nn : 0 ≤ giniXi0 (expTilt μ lam) := giniXi0_nonneg _
      have h_lhs : 0 ≤ lam * (c1 * giniXi1 (expTilt μ lam)) * laplaceTransform μ lam ^ n :=
        mul_nonneg (mul_nonneg hlam_pos.le (mul_nonneg hc1_nn h1_nn)) (pow_nonneg hL_nn n)
      rw [Real.norm_of_nonneg h_lhs]
      have hle : c1 * giniXi1 (expTilt μ lam) ≤
          2 * (n : ℝ) * ((n : ℝ) - 1) * giniXi2 (expTilt μ lam) +
            4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * giniXi1 (expTilt μ lam) +
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * giniXi0 (expTilt μ lam) := by
        have hadd2 := mul_nonneg hc2_pos.le h2_nn
        have hadd0 := mul_nonneg hc0_nn h0_nn
        dsimp only [c2, c1, c0] at *
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hlam_pos.le)
        (pow_nonneg hL_nn n)
  have hI0 : IntegrableOn
      (fun lam : ℝ ↦ lam * (c0 * giniXi0 (expTilt μ lam)) * laplaceTransform μ lam ^ n)
      (Set.Ioi (0 : ℝ)) := by
    refine hFull_int.mono' ?_ ?_
    · exact (((measurable_id.aemeasurable.mul
        ((aemeasurable_giniXi0_expTilt hμ_nn).const_mul c0)).mul
        ((measurable_laplaceTransform μ).pow_const n).aemeasurable)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam ↦ ?_
      have hlam_pos : 0 < lam := mem_Ioi.mp hlam
      have hL_nn : 0 ≤ laplaceTransform μ lam := (laplaceTransform_pos hμ_nn hlam_pos.le).le
      have h2_nn : 0 ≤ giniXi2 (expTilt μ lam) := giniXi2_nonneg _
      have h1_nn : 0 ≤ giniXi1 (expTilt μ lam) := giniXi1_nonneg _
      have h0_nn : 0 ≤ giniXi0 (expTilt μ lam) := giniXi0_nonneg _
      have h_lhs : 0 ≤ lam * (c0 * giniXi0 (expTilt μ lam)) * laplaceTransform μ lam ^ n :=
        mul_nonneg (mul_nonneg hlam_pos.le (mul_nonneg hc0_nn h0_nn)) (pow_nonneg hL_nn n)
      rw [Real.norm_of_nonneg h_lhs]
      have hle : c0 * giniXi0 (expTilt μ lam) ≤
          2 * (n : ℝ) * ((n : ℝ) - 1) * giniXi2 (expTilt μ lam) +
            4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * giniXi1 (expTilt μ lam) +
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * giniXi0 (expTilt μ lam) := by
        have hadd2 := mul_nonneg hc2_pos.le h2_nn
        have hadd1 := mul_nonneg hc1_nn h1_nn
        dsimp only [c2, c1, c0] at *
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hlam_pos.le)
        (pow_nonneg hL_nn n)
  have hsplit : (∫ lam in Set.Ioi (0 : ℝ),
        lam * (c2 * giniXi2 (expTilt μ lam) + c1 * giniXi1 (expTilt μ lam) +
          c0 * giniXi0 (expTilt μ lam)) * laplaceTransform μ lam ^ n) =
      (∫ lam in Set.Ioi (0 : ℝ),
        lam * (c2 * giniXi2 (expTilt μ lam)) * laplaceTransform μ lam ^ n) +
      (∫ lam in Set.Ioi (0 : ℝ),
        lam * (c1 * giniXi1 (expTilt μ lam)) * laplaceTransform μ lam ^ n) +
      (∫ lam in Set.Ioi (0 : ℝ),
        lam * (c0 * giniXi0 (expTilt μ lam)) * laplaceTransform μ lam ^ n) := by
    let g2 : ℝ → ℝ := fun lam ↦ lam * (c2 * giniXi2 (expTilt μ lam)) * laplaceTransform μ lam ^ n
    let g1 : ℝ → ℝ := fun lam ↦ lam * (c1 * giniXi1 (expTilt μ lam)) * laplaceTransform μ lam ^ n
    let g0 : ℝ → ℝ := fun lam ↦ lam * (c0 * giniXi0 (expTilt μ lam)) * laplaceTransform μ lam ^ n
    have hfun : (fun lam : ℝ ↦
          lam * (c2 * giniXi2 (expTilt μ lam) + c1 * giniXi1 (expTilt μ lam) +
            c0 * giniXi0 (expTilt μ lam)) * laplaceTransform μ lam ^ n) =
        fun lam : ℝ ↦ g2 lam + g1 lam + g0 lam := by
      ext lam; dsimp only [g2, g1, g0]; ring
    rw [hfun]
    change (∫ lam in Set.Ioi (0 : ℝ), (g2 + g1) lam + g0 lam) = _
    rw [integral_add (hI2.add hI1) hI0]
    change (∫ lam in Set.Ioi (0 : ℝ), g2 lam + g1 lam) + _ = _
    rw [integral_add hI2 hI1]
  have hp2 : (∫ lam in Set.Ioi (0 : ℝ),
        lam * (c2 * giniXi2 (expTilt μ lam)) * laplaceTransform μ lam ^ n) =
      (c2 * giniXi2 μ) * ∫ lam in Set.Ioi (0 : ℝ),
        lam * giniXiTiltRatio2 μ lam * laplaceTransform μ lam ^ n := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
    rw [giniXiTiltRatio2_def]
    field_simp [hXi2_pos.ne']
  have hp1 : (∫ lam in Set.Ioi (0 : ℝ),
        lam * (c1 * giniXi1 (expTilt μ lam)) * laplaceTransform μ lam ^ n) =
      (c1 * giniXi1 μ) * ∫ lam in Set.Ioi (0 : ℝ),
        lam * giniXiTiltRatio1 μ lam * laplaceTransform μ lam ^ n := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
    rw [giniXiTiltRatio1_def]
    field_simp [hXi1_pos.ne']
  have hp0 : (∫ lam in Set.Ioi (0 : ℝ),
        lam * (c0 * giniXi0 (expTilt μ lam)) * laplaceTransform μ lam ^ n) =
      (c0 * giniXi0 μ) * ∫ lam in Set.Ioi (0 : ℝ),
        lam * giniXiTiltRatio0 μ lam * laplaceTransform μ lam ^ n := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
    rw [giniXiTiltRatio0_def]
    field_simp [hXi0_pos.ne']
  rw [expectation_sampleGini_sq hn r hIndep hLaw hNonneg]
  change (4 * ((n : ℝ) - 1) ^ 2)⁻¹ *
      (∫ lam in Set.Ioi (0 : ℝ),
        lam * (c2 * giniXi2 (expTilt μ lam) + c1 * giniXi1 (expTilt μ lam) +
          c0 * giniXi0 (expTilt μ lam)) * laplaceTransform μ lam ^ n) +
      r ^ 2 * ℙ.real {ω | X ⟨0, by omega⟩ ω = 0} ^ n = _
  rw [hsplit, hp2, hp1, hp0]
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  dsimp only [c2, c1, c0]
  field_simp [hn1_ne]
  ring

end Papers.arxiv_2509_14428
