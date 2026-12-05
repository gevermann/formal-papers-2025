module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilan Adler, Richard M. Karp, Sheldon M.
   Ross, "Improved Bounds on the Probability of a Union and on the Number of Events that Occur",
   arXiv:2505.12243 (v1), https://arxiv.org/abs/2505.12243v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2505_12243.RandomPermBounds

/-!
# Worked Independent-Events Example and Table Verification (`arXiv:2505.12243v1` Section 3)

Formalizes the concrete worked example of Ilan Adler, Richard M. Karp, and Sheldon M. Ross,
*Improved Bounds on the Probability of a Union and on the Number of Events that Occur*
(`arXiv:2505.12243v1`, Section 3, `main.tex:267-312`):

- Proves exact rational values of $S_1, S_2, S_3$, the lower and upper bounds at $r = 1$, $k = 2$
  from Eq. (1) (`eq:inc_exc`), Theorem 3 (`thm:Benf`), Theorem 4 (`thm:r_max`), and Theorem 5
  (`thm:av_perm`), and the bounding chain $S_1 - S_2 + \text{LB} \le P(X \ge 1) \le S_1 - S_2 +
  S_3$ (`main.tex:273`) for any probability space with 3-way product intersections
  $P(\bigcap_{t \in s} A_t) = \prod_{t \in s} \alpha_t$ (`1 ≤ s.card ≤ 3`,
  $\alpha_t = (t + 19)/100$) (`example_partial_product_bounds`).
- Constructs the concrete product Bernoulli probability space on `Fin 6 → Bool` witnessing this
  model (`exampleMeasure`, `exampleEvent`, `exampleMeasure_real_biInter`,
  `example_indep_model_bounds`).
- Proves that the printed table entry `0.7871` for Theorem 5 (`main.tex:306-307`) strictly exceeds
  the true union probability $P(X \ge 1) = 1197392257 / 1562500000 \approx 0.76633104448$, whereas
  the exact Theorem 5 lower bound evaluates to $437949 / 625000 = 0.7007184$
  (`example_table_thm5_counterexample`).

## Main declarations

- `Papers.arxiv_2505_12243.exampleProb`
- `Papers.arxiv_2505_12243.exampleMeasure`
- `Papers.arxiv_2505_12243.exampleEvent`
- `Papers.arxiv_2505_12243.measurableSet_exampleEvent`
- `Papers.arxiv_2505_12243.exampleMeasure_real_biInter`
- `Papers.arxiv_2505_12243.example_partial_product_bounds`
- `Papers.arxiv_2505_12243.example_indep_model_bounds`
- `Papers.arxiv_2505_12243.example_table_thm5_counterexample`

## Source correspondence

- Section 3 Example (`main.tex:267-312`): `exampleProb`, `exampleMeasure`, `exampleEvent`,
  `example_partial_product_bounds`, `example_indep_model_bounds`,
  `example_table_thm5_counterexample`.

## Formalization Notes

- Section 3 Example table (`main.tex:306-307`): for $n = 6$, $k = 2$, $r = 1$, and events with
  3-way product intersections $\alpha_t = (t + 18)/100$, the table reports `0.1896` and `0.7871`
  for Theorem 5, whereas the exact Theorem 5 formula yields `0.1032184` and `0.7007184` (indeed on
  the product Bernoulli space $P(X \ge 1) = 0.76633104448 < 0.7871$). See
  `example_indep_model_bounds`, `example_table_thm5_counterexample`, and
  `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal unitInterval

namespace Papers.arxiv_2505_12243

section Section3Example

/-- The marginal probability $(t + 19) / 100$ for $t \in \mathrm{Fin}\,6$ in the Section 3
Example (`main.tex:267-269`, 0-indexed for $1$-based $t + 18$). -/
@[expose] noncomputable def exampleProb (t : Fin 6) : ℝ := ((t : ℕ) + 19 : ℕ) / (100 : ℝ)

/-- Definitional equation for `exampleProb`. -/
theorem exampleProb_def (t : Fin 6) :
    exampleProb t = ((t : ℕ) + 19 : ℕ) / (100 : ℝ) :=
  rfl

/-- Product probability measure on `Fin 6 → Bool` representing 6 independent Bernoulli events
with $P(A_t) = \mathrm{exampleProb}\,t$ (`main.tex:267-269`). -/
@[expose] noncomputable def exampleMeasure : Measure (Fin 6 → Bool) :=
  Measure.pi fun t : Fin 6 ↦
    ProbabilityTheory.bernoulliMeasure (true : Bool) (false : Bool)
      ⟨exampleProb t, by fin_cases t <;> norm_num [exampleProb],
        by fin_cases t <;> norm_num [exampleProb]⟩

/-- Definitional equation for `exampleMeasure`. -/
theorem exampleMeasure_def :
    exampleMeasure = Measure.pi fun t : Fin 6 ↦
      ProbabilityTheory.bernoulliMeasure (true : Bool) (false : Bool)
        ⟨exampleProb t, by fin_cases t <;> norm_num [exampleProb],
          by fin_cases t <;> norm_num [exampleProb]⟩ :=
  rfl

/-- `exampleMeasure` is a probability measure on `Fin 6 → Bool`. -/
instance instIsProbabilityMeasureExampleMeasure : IsProbabilityMeasure exampleMeasure := by
  dsimp only [exampleMeasure]
  infer_instance

/-- The 6 coordinate events $A_t = \{\omega \mid \omega\,t = \mathrm{true}\}$ in the Section 3
Example (`main.tex:267-269`). -/
@[expose] def exampleEvent (t : Fin 6) : Set (Fin 6 → Bool) := {ω | ω t = true}

/-- Definitional equation for `exampleEvent`. -/
theorem exampleEvent_def (t : Fin 6) : exampleEvent t = {ω | ω t = true} :=
  rfl

/-- Membership characterization for `exampleEvent`. -/
@[simp]
theorem mem_exampleEvent_iff (t : Fin 6) (ω : Fin 6 → Bool) :
    ω ∈ exampleEvent t ↔ ω t = true :=
  Iff.rfl

/-- Each coordinate event `exampleEvent t` is measurable. -/
lemma measurableSet_exampleEvent (t : Fin 6) : MeasurableSet (exampleEvent t) := by
  change MeasurableSet ((fun ω : Fin 6 → Bool ↦ ω t) ⁻¹' {true})
  exact measurable_pi_apply t (MeasurableSet.singleton true)

private lemma exampleProb_strictMono : StrictMono exampleProb := by
  intro a b hab
  dsimp only [exampleProb]
  have hlt : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_lt.mpr hab
  push_cast
  linarith

private lemma exampleProb_pos (t : Fin 6) : 0 < exampleProb t := by
  dsimp only [exampleProb]; positivity

/-- Product-intersection formula for `(exampleMeasure, exampleEvent)` on every subset
`s : Finset (Fin 6)`. -/
theorem exampleMeasure_real_biInter (s : Finset (Fin 6)) :
    exampleMeasure.real (⋂ t ∈ s, exampleEvent t) = ∏ t ∈ s, exampleProb t := by
  classical
  let U : Fin 6 → Set Bool := fun t ↦ if t ∈ s then {true} else Set.univ
  have hset : (⋂ t ∈ s, exampleEvent t) = Set.pi Set.univ U := by
    ext ω
    simp only [Set.mem_iInter, exampleEvent, Set.mem_ofPred_eq, Set.mem_univ_pi, U]
    constructor
    · intro h t
      by_cases ht : t ∈ s
      · simp [ht, h t ht]
      · simp [ht]
    · intro h t ht
      simpa [ht] using h t
  rw [hset, measureReal_def, exampleMeasure, Measure.pi_pi]
  have hterm : ∀ t : Fin 6,
      (ProbabilityTheory.bernoulliMeasure true false
        ⟨exampleProb t, by fin_cases t <;> norm_num [exampleProb],
          by fin_cases t <;> norm_num [exampleProb]⟩) (U t) =
        ENNReal.ofReal (if t ∈ s then exampleProb t else 1) := fun t ↦ by
    by_cases ht : t ∈ s
    · have hmem : (true : Bool) ∈ ({true} : Set Bool) := rfl
      have hnmem : (false : Bool) ∉ ({true} : Set Bool) := by simp
      simp only [U, ht, ↓reduceIte, ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
        (MeasurableSet.singleton true) hmem hnmem]
      rw [ENNReal.ofReal_eq_coe_nnreal]
      rfl
    · simp only [U, ht, ↓reduceIte, measure_univ, ENNReal.ofReal_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_prod_of_nonneg fun t _ ↦ by
    split_ifs
    · exact (exampleProb_pos t).le
    · exact zero_le_one]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun t _ ↦ by
    split_ifs
    · exact (exampleProb_pos t).le
    · exact zero_le_one)]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t ↦ t ∈ s)]
  have hfilt1 : Finset.univ.filter (fun t : Fin 6 ↦ t ∈ s) = s := by ext t; simp
  have hprod1 : ∏ t ∈ Finset.univ.filter (fun t : Fin 6 ↦ t ∈ s),
      (if t ∈ s then exampleProb t else 1) = ∏ t ∈ s, exampleProb t := by
    rw [hfilt1]
    exact Finset.prod_congr rfl fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hprod2 : ∏ t ∈ Finset.univ.filter (fun t : Fin 6 ↦ ¬t ∈ s),
      (if t ∈ s then exampleProb t else 1) = 1 :=
    Finset.prod_eq_one fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp ht).2
  rw [hprod1, hprod2, mul_one]

private lemma exampleMeasure_real_union_all :
    exampleMeasure.real {ω | 1 ≤ eventCount exampleEvent ω} =
      (1197392257 : ℝ) / 1562500000 := by
  classical
  have hcompl : {ω : Fin 6 → Bool | 1 ≤ eventCount exampleEvent ω} =
      (Set.pi Set.univ fun _ : Fin 6 ↦ ({false} : Set Bool))ᶜ := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      eventCount_apply]
    constructor
    · intro hge hfalse
      have h0 : ∑ i : Fin 6, (exampleEvent i).indicator 1 ω = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [exampleEvent, hfalse i]
      omega
    · intro hne
      push Not at hne
      obtain ⟨i, hi⟩ := hne
      have htrue : ω i = true := by cases h : ω i <;> simp_all
      have hi1 : (exampleEvent i).indicator (1 : (Fin 6 → Bool) → ℕ) ω = 1 := by
        simp [exampleEvent, htrue]
      have hge1 : 1 ≤ ∑ j : Fin 6, (exampleEvent j).indicator (1 : (Fin 6 → Bool) → ℕ) ω := by
        calc
          1 = (exampleEvent i).indicator (1 : (Fin 6 → Bool) → ℕ) ω := hi1.symm
          _ ≤ ∑ j : Fin 6, (exampleEvent j).indicator (1 : (Fin 6 → Bool) → ℕ) ω :=
              Finset.single_le_sum (f := fun j ↦ (exampleEvent j).indicator
                (1 : (Fin 6 → Bool) → ℕ) ω) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact hge1
  have hm : MeasurableSet (Set.pi Set.univ fun _ : Fin 6 ↦ ({false} : Set Bool)) :=
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.singleton false
  rw [hcompl, probReal_compl_eq_one_sub hm, measureReal_def, exampleMeasure, Measure.pi_pi]
  have hterm : ∀ t : Fin 6,
      (ProbabilityTheory.bernoulliMeasure true false
        ⟨exampleProb t, by fin_cases t <;> norm_num [exampleProb],
          by fin_cases t <;> norm_num [exampleProb]⟩) {false} =
        ENNReal.ofReal (1 - exampleProb t) := fun t ↦ by
    let p : unitInterval := ⟨exampleProb t, by fin_cases t <;> norm_num [exampleProb],
      by fin_cases t <;> norm_num [exampleProb]⟩
    have hnmem : (true : Bool) ∉ ({false} : Set Bool) := by simp
    have hmem : (false : Bool) ∈ ({false} : Set Bool) := rfl
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton false)
      hnmem hmem]
    have hnn : (⟨1 - exampleProb t, by fin_cases t <;> norm_num [exampleProb]⟩ : NNReal) =
        unitInterval.toNNReal (σ p) := by
      ext
      simp [p, unitInterval.coe_symm_eq]
    rw [← hnn, ENNReal.ofReal_eq_coe_nnreal]
    rfl
  simp_rw [hterm]
  rw [← ENNReal.ofReal_prod_of_nonneg fun t _ ↦ by fin_cases t <;> norm_num [exampleProb]]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun t _ ↦ by
    fin_cases t <;> norm_num [exampleProb])]
  norm_num [Fin.prod_univ_succ, exampleProb]

private lemma powersetCard2_fin6_eq :
    (Finset.univ : Finset (Fin 6)).powersetCard 2 =
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 6 × Fin 6 ↦ p.1 < p.2).image
        fun p ↦ ({p.1, p.2} : Finset (Fin 6)) := by
  ext s
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · intro hs
    rw [Finset.card_eq_two] at hs
    obtain ⟨a, b, hab, hs_eq⟩ := hs
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact ⟨(a, b), hlt, hs_eq.symm⟩
    · exact absurd heq hab
    · exact ⟨(b, a), hgt, (Finset.pair_comm b a).trans hs_eq.symm⟩
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    exact Finset.card_pair hab.ne

private lemma sum_powersetCard2_fin6 (f : Finset (Fin 6) → ℝ) :
    ∑ s ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2, f s =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin 6 × Fin 6 ↦ p.1 < p.2),
        f {p.1, p.2} := by
  rw [powersetCard2_fin6_eq, Finset.sum_image]
  intro p hp q hq h
  dsimp only at h
  have hp' := (Finset.mem_filter.mp hp).2
  have hq' := (Finset.mem_filter.mp hq).2
  have ha : p.1 ∈ ({q.1, q.2} : Finset (Fin 6)) := h ▸ by simp
  have hb : p.2 ∈ ({q.1, q.2} : Finset (Fin 6)) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;>
    exact Prod.ext (by omega) (by omega)

private lemma powersetCard3_fin6_eq :
    (Finset.univ : Finset (Fin 6)).powersetCard 3 =
      ((Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter
        fun p : Fin 6 × Fin 6 × Fin 6 ↦ p.1 < p.2.1 ∧ p.2.1 < p.2.2).image
        fun p ↦ ({p.1, p.2.1, p.2.2} : Finset (Fin 6)) := by
  ext s
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · intro hs
    obtain ⟨a, t, hat, hs_eq, ht⟩ := Finset.card_eq_succ.mp hs
    rw [Finset.card_eq_two] at ht
    rcases ht with ⟨b, c, hbc, ht_eq⟩
    have hs_abc : s = insert a {b, c} := hs_eq.symm.trans (congrArg (insert a) ht_eq)
    have hat' : a ∉ ({b, c} : Finset (Fin 6)) := ht_eq ▸ hat
    have hab : a ≠ b := fun h ↦ hat' (h ▸ by simp)
    have hac : a ≠ c := fun h ↦ hat' (h ▸ by simp)
    rcases lt_trichotomy b c with hbc' | heq_bc | hcb'
    · rcases lt_trichotomy a b with hab' | heq_ab | hba'
      · exact ⟨(a, b, c), ⟨hab', hbc'⟩, hs_abc.symm⟩
      · exact absurd heq_ab hab
      · rcases lt_trichotomy a c with hac' | heq_ac | hca'
        · refine ⟨(b, a, c), ⟨hba', hac'⟩, ?_⟩
          rw [hs_abc]; ext x; simp [or_left_comm]
        · exact absurd heq_ac hac
        · refine ⟨(b, c, a), ⟨hbc', hca'⟩, ?_⟩
          rw [hs_abc]; ext x; simp [or_comm, or_left_comm]
    · exact absurd heq_bc hbc
    · rcases lt_trichotomy a c with hac' | heq_ac | hca'
      · refine ⟨(a, c, b), ⟨hac', hcb'⟩, ?_⟩
        rw [hs_abc]; ext x; simp [or_comm]
      · exact absurd heq_ac hac
      · rcases lt_trichotomy a b with hab' | heq_ab | hba'
        · refine ⟨(c, a, b), ⟨hca', hab'⟩, ?_⟩
          rw [hs_abc]; ext x; simp [or_comm, or_left_comm]
        · exact absurd heq_ab hab
        · refine ⟨(c, b, a), ⟨hcb', hba'⟩, ?_⟩
          rw [hs_abc]; ext x; simp [or_comm, or_left_comm]
  · rintro ⟨⟨a, b, c⟩, ⟨hab, hbc⟩, rfl⟩
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
    simp [hab.ne, (hab.trans hbc).ne]

private lemma sumInterProb_example_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Fin 6 → Set Ω}
    (hprod : ∀ s : Finset (Fin 6), 1 ≤ s.card → s.card ≤ 3 →
      P.real (⋂ t ∈ s, A t) = ∏ t ∈ s, exampleProb t) :
    sumInterProb P A 1 = (129 : ℝ) / 100 := by
  rw [sumInterProb_def]
  have hpow : (Finset.univ : Finset (Fin 6)).powersetCard 1 =
      Finset.univ.image fun a : Fin 6 ↦ {a} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
      Finset.mem_univ, Finset.card_eq_one]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
  rw [hpow, Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
  have hterm : ∀ a : Fin 6, P.real (⋂ t ∈ ({a} : Finset (Fin 6)), A t) = exampleProb a :=
    fun a ↦ by
      rw [hprod {a} (by simp) (by simp), Finset.prod_singleton]
  simp_rw [hterm]
  norm_num [Fin.sum_univ_succ, exampleProb]

private lemma sumInterProb_example_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Fin 6 → Set Ω}
    (hprod : ∀ s : Finset (Fin 6), 1 ≤ s.card → s.card ≤ 3 →
      P.real (⋂ t ∈ s, A t) = ∏ t ∈ s, exampleProb t) :
    sumInterProb P A 2 = (277 : ℝ) / 400 := by
  rw [sumInterProb_def, sum_powersetCard2_fin6, Finset.sum_filter, Finset.sum_product]
  have hterm : ∀ a b : Fin 6,
      (if a < b then P.real (⋂ t ∈ ({a, b} : Finset (Fin 6)), A t) else 0) =
        if a < b then exampleProb a * exampleProb b else 0 := fun a b ↦ by
    split_ifs with h
    · have hcard : ({a, b} : Finset (Fin 6)).card = 2 := Finset.card_pair h.ne
      rw [hprod {a, b} (by omega) (by omega), Finset.prod_pair h.ne]
    · rfl
  simp_rw [hterm]
  norm_num [Fin.sum_univ_succ, exampleProb]

private lemma sumInterProb_example_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Fin 6 → Set Ω}
    (hprod : ∀ s : Finset (Fin 6), 1 ≤ s.card → s.card ≤ 3 →
      P.real (⋂ t ∈ s, A t) = ∏ t ∈ s, exampleProb t) :
    sumInterProb P A 3 = (39603 : ℝ) / 200000 := by
  rw [sumInterProb_def, powersetCard3_fin6_eq, Finset.sum_image]
  · rw [Finset.sum_filter]
    simp only [Finset.sum_product]
    have hterm : ∀ a b c : Fin 6,
        (if a < b ∧ b < c then P.real (⋂ t ∈ ({a, b, c} : Finset (Fin 6)), A t) else 0) =
          if a < b ∧ b < c then exampleProb a * (exampleProb b * exampleProb c) else 0 :=
      fun a b c ↦ by
        split_ifs with h
        · have hnot : a ∉ ({b, c} : Finset (Fin 6)) := by
            simp [h.1.ne, (h.1.trans h.2).ne]
          have hcard : ({a, b, c} : Finset (Fin 6)).card = 3 := by
            rw [Finset.card_insert_of_notMem hnot, Finset.card_pair h.2.ne]
          rw [hprod {a, b, c} (by omega) (by omega), Finset.prod_insert hnot,
            Finset.prod_pair h.2.ne]
        · rfl
    simp_rw [hterm]
    norm_num [Fin.sum_univ_succ, exampleProb]
  · intro p hp q hq h
    dsimp only at h
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have ha : p.1 ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin 6)) := h ▸ by simp
    have hb : p.2.1 ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin 6)) := h ▸ by simp
    have hc : p.2.2 ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin 6)) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 <;>
      rcases hc with h3 | h3 | h3 <;>
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

private lemma tailMaxInterProb_pair_fin6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Fin 6 → Set Ω}
    (hprod : ∀ s : Finset (Fin 6), 1 ≤ s.card → s.card ≤ 3 →
      P.real (⋂ t ∈ s, A t) = ∏ t ∈ s, exampleProb t)
    {a b : Fin 6} (hab : a < b) :
    tailMaxInterProb P A ({a, b} : Finset (Fin 6)) 1 =
      if b < 5 then exampleProb a * exampleProb b * exampleProb 5 else 0 := by
  rw [tailMaxInterProb_def]
  split_ifs with hne hb5 hb5
  · refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro T hT
      obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp (mem_tailTuples_iff.mp hT).2
      have ht5 : t ≤ 5 := Fin.le_last t
      have hpair : ({a, b} : Finset (Fin 6)) ∪ {t} = {a, b, t} := by ext x; simp
      have htb : b < t := (mem_tailTuples_iff.mp hT).1 t (Finset.mem_singleton_self t) b (by simp)
      have hnot : a ∉ ({b, t} : Finset (Fin 6)) := by simp [hab.ne, (hab.trans htb).ne]
      have hcard : ({a, b, t} : Finset (Fin 6)).card = 3 := by
        rw [Finset.card_insert_of_notMem hnot, Finset.card_pair htb.ne]
      rw [hpair, hprod {a, b, t} (by omega) (by omega),
        Finset.prod_insert hnot, Finset.prod_pair htb.ne]
      have hle : exampleProb t ≤ exampleProb 5 := exampleProb_strictMono.monotone ht5
      have ha_pos := (exampleProb_pos a).le
      have hb_pos := (exampleProb_pos b).le
      nlinarith [mul_nonneg ha_pos hb_pos]
    · have hT5 : ({5} : Finset (Fin 6)) ∈ tailTuples ({a, b} : Finset (Fin 6)) 1 := by
        refine mem_tailTuples_iff.mpr ⟨fun t ht r hr ↦ ?_, Finset.card_singleton _⟩
        rw [Finset.mem_singleton.mp ht]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact hab.trans hb5
        · exact hb5
      have hpair5 : ({a, b} : Finset (Fin 6)) ∪ {5} = {a, b, 5} := by ext x; simp
      have hnot5 : a ∉ ({b, 5} : Finset (Fin 6)) := by simp [hab.ne, (hab.trans hb5).ne]
      have hcard5 : ({a, b, 5} : Finset (Fin 6)).card = 3 := by
        rw [Finset.card_insert_of_notMem hnot5, Finset.card_pair hb5.ne]
      calc
        exampleProb a * exampleProb b * exampleProb 5
          = P.real (⋂ x ∈ ({a, b} : Finset (Fin 6)) ∪ {5}, A x) := by
              rw [hpair5, hprod {a, b, 5} (by omega) (by omega),
                Finset.prod_insert hnot5, Finset.prod_pair hb5.ne]
              ring
        _ ≤ (tailTuples ({a, b} : Finset (Fin 6)) 1).sup' hne
              (fun T ↦ P.real (⋂ x ∈ ({a, b} : Finset (Fin 6)) ∪ T, A x)) :=
            Finset.le_sup' (f := fun T ↦ P.real
              (⋂ x ∈ ({a, b} : Finset (Fin 6)) ∪ T, A x)) hT5
  · exfalso
    obtain ⟨T, hT⟩ := hne
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp (mem_tailTuples_iff.mp hT).2
    have htb : b < t := (mem_tailTuples_iff.mp hT).1 t (Finset.mem_singleton_self t) b (by simp)
    have ht5 : t ≤ 5 := Fin.le_last t
    omega
  · exfalso
    refine hne ⟨{5}, mem_tailTuples_iff.mpr ⟨fun t ht r hr ↦ ?_, Finset.card_singleton _⟩⟩
    rw [Finset.mem_singleton.mp ht]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hab.trans hb5
    · exact hb5
  · rfl

private lemma tailMaxInterSum_example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Fin 6 → Set Ω}
    (hprod : ∀ s : Finset (Fin 6), 1 ≤ s.card → s.card ≤ 3 →
      P.real (⋂ t ∈ s, A t) = ∏ t ∈ s, exampleProb t) :
    tailMaxInterSum P A 2 1 = (2643 : ℝ) / 25000 := by
  rw [tailMaxInterSum_def, Nat.add_sub_cancel, sum_powersetCard2_fin6, Finset.sum_filter,
    Finset.sum_product]
  have hterm : ∀ a b : Fin 6,
      (if a < b then tailMaxInterProb P A {a, b} 1 else 0) =
        if a < b ∧ b < 5 then exampleProb a * exampleProb b * exampleProb 5 else 0 := fun a b ↦ by
    split_ifs with h1 h2 h2
    · rw [tailMaxInterProb_pair_fin6 hprod h1, ite_eq_left_iff.mpr fun h ↦ absurd h2.2 h]
    · rw [tailMaxInterProb_pair_fin6 hprod h1, ite_eq_right_iff.mpr fun h ↦ absurd ⟨h1, h⟩ h2]
    · exact absurd h2.1 h1
    · rfl
  simp_rw [hterm]
  norm_num [Fin.sum_univ_succ, exampleProb]

private lemma orderStatistic_eq_apply_of_strictMono {ι : Type*} [Fintype ι] {m : ℕ}
    (e : Fin m ≃ ι) {f : ι → ℝ} (hf : StrictMono (f ∘ e)) (k : Fin (Fintype.card ι)) :
    Fintype.orderStatistic k f =
      f (e (k.cast ((Fintype.card_fin m).symm.trans (Fintype.card_congr e)).symm)) := by
  let k' : Fin m := k.cast ((Fintype.card_fin m).symm.trans (Fintype.card_congr e)).symm
  rw [Fintype.orderStatistic_eq_iff]
  have hle_card : (Finset.univ.filter fun i : ι ↦ f i ≤ f (e k')).card = (k' : ℕ) + 1 := by
    have hbij : (Finset.univ.filter fun i : ι ↦ f i ≤ f (e k')).card =
        (Finset.univ.filter fun j : Fin m ↦ f (e j) ≤ f (e k')).card :=
      Finset.card_bij (fun i _ ↦ e.symm i)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hi ⊢
          exact hi)
        (fun _ _ _ _ h ↦ e.symm.injective h)
        (fun j hj ↦ ⟨e j, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj, Equiv.symm_apply_apply e j⟩)
    rw [hbij]
    have hIic : (Finset.univ.filter fun j : Fin m ↦ f (e j) ≤ f (e k')) = Finset.Iic k' := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      exact hf.le_iff_le
    rw [hIic, Fin.card_Iic]
  have hlt_card : (Finset.univ.filter fun i : ι ↦ f i < f (e k')).card = (k' : ℕ) := by
    have hbij : (Finset.univ.filter fun i : ι ↦ f i < f (e k')).card =
        (Finset.univ.filter fun j : Fin m ↦ f (e j) < f (e k')).card :=
      Finset.card_bij (fun i _ ↦ e.symm i)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hi ⊢
          exact hi)
        (fun _ _ _ _ h ↦ e.symm.injective h)
        (fun j hj ↦ ⟨e j, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj, Equiv.symm_apply_apply e j⟩)
    rw [hbij]
    have hIio : (Finset.univ.filter fun j : Fin m ↦ f (e j) < f (e k')) = Finset.Iio k' := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      exact hf.lt_iff_lt
    rw [hIio, Fin.card_Iio]
  rw [hle_card, hlt_card]
  simp [k']

private lemma kthLargest_pair_sum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Fin 6 → Set Ω}
    (hprod : ∀ s : Finset (Fin 6), 1 ≤ s.card → s.card ≤ 3 →
      P.real (⋂ t ∈ s, A t) = ∏ t ∈ s, exampleProb t)
    (R : Finset (Fin 6)) (hR : R.card = 2)
    (x₀ x₁ x₂ x₃ : Fin 6) (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hx₀ : x₀ ∉ R) (hx₁ : x₁ ∉ R) (hx₂ : x₂ ∉ R) (hx₃ : x₃ ∉ R) :
    (∑ s : Fin (Fintype.card {j : Fin 6 // j ∉ R}),
        kthLargestTailInterProb P A R s *
          (((2 : ℕ) : ℝ) / ((((2 : ℕ) : ℝ) + ((s : ℕ) + 1)) * (((2 : ℕ) : ℝ) + (s : ℕ))))) =
      (∏ r ∈ R, exampleProb r) *
        (exampleProb x₃ * (2 / ((2 + 1) * (2 + 0))) +
         exampleProb x₂ * (2 / ((2 + 2) * (2 + 1))) +
         exampleProb x₁ * (2 / ((2 + 3) * (2 + 2))) +
         exampleProb x₀ * (2 / ((2 + 4) * (2 + 3)))) := by
  let vals : Fin 4 → {j : Fin 6 // j ∉ R} :=
    ![⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, ⟨x₃, hx₃⟩]
  have hvals_strict : StrictMono (fun i : Fin 4 ↦ (vals i).1) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [vals] <;> omega
  have hcard : Fintype.card {j : Fin 6 // j ∉ R} = 4 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hR]
  have hbij : Function.Bijective vals := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h ↦ hvals_strict.injective (congrArg Subtype.val h), by simp [hcard]⟩
  let eInc : Fin 4 ≃ {j : Fin 6 // j ∉ R} := Equiv.ofBijective vals hbij
  let eDesc : Fin 4 ≃ {j : Fin 6 // j ∉ R} := Fin.revPerm.trans eInc
  have hprod_pos : 0 < ∏ r ∈ R, exampleProb r := Finset.prod_pos fun r _ ↦ exampleProb_pos r
  have hins_card : ∀ y : {j : Fin 6 // j ∉ R}, (insert y.1 R).card = 3 := fun y ↦ by
    rw [Finset.card_insert_of_notMem y.2, hR]
  have hf_strict : StrictMono
      ((fun j : {j : Fin 6 // j ∉ R} ↦
          -P.real ((⋂ r ∈ R, A r) ∩ A j.1)) ∘ eDesc) := by
    intro i j hij
    dsimp only [Function.comp_apply]
    have hset : ∀ y : {j : Fin 6 // j ∉ R},
        (⋂ r ∈ R, A r) ∩ A y.1 = ⋂ r ∈ insert y.1 R, A r :=
      fun y ↦ by ext ω; simp [and_comm]
    rw [hset, hset, hprod (insert (eDesc i).1 R) (by have := hins_card (eDesc i); omega)
        (by have := hins_card (eDesc i); omega),
      hprod (insert (eDesc j).1 R) (by have := hins_card (eDesc j); omega)
        (by have := hins_card (eDesc j); omega),
      Finset.prod_insert (eDesc i).2, Finset.prod_insert (eDesc j).2]
    change -(exampleProb (eInc i.rev).1 * ∏ r ∈ R, exampleProb r) <
      -(exampleProb (eInc j.rev).1 * ∏ r ∈ R, exampleProb r)
    have hlt : exampleProb (eInc j.rev).1 < exampleProb (eInc i.rev).1 :=
      exampleProb_strictMono (hvals_strict (Fin.rev_lt_rev.mpr hij))
    nlinarith
  have hkth : ∀ s : Fin (Fintype.card {j : Fin 6 // j ∉ R}),
      kthLargestTailInterProb P A R s =
        (∏ r ∈ R, exampleProb r) * exampleProb (eDesc (s.cast hcard)).1 := fun s ↦ by
    rw [kthLargestTailInterProb_def, orderStatistic_eq_apply_of_strictMono eDesc hf_strict s]
    have hset : (⋂ r ∈ R, A r) ∩ A (eDesc (s.cast hcard)).1 =
        ⋂ r ∈ insert (eDesc (s.cast hcard)).1 R, A r := by
      ext ω; simp [and_comm]
    rw [hset, hprod (insert (eDesc (s.cast hcard)).1 R)
        (by have := hins_card (eDesc (s.cast hcard)); omega)
        (by have := hins_card (eDesc (s.cast hcard)); omega),
      Finset.prod_insert (eDesc (s.cast hcard)).2]
    ring
  simp_rw [hkth]
  have hreindex : (∑ s : Fin (Fintype.card {j : Fin 6 // j ∉ R}),
      ((∏ r ∈ R, exampleProb r) * exampleProb (eDesc (s.cast hcard)).1) *
        (((2 : ℕ) : ℝ) / ((((2 : ℕ) : ℝ) + ((s : ℕ) + 1)) * (((2 : ℕ) : ℝ) + (s : ℕ))))) =
      (∏ r ∈ R, exampleProb r) * ∑ s : Fin 4,
        exampleProb (eDesc s).1 *
          (((2 : ℕ) : ℝ) / ((((2 : ℕ) : ℝ) + ((s : ℕ) + 1)) * (((2 : ℕ) : ℝ) + (s : ℕ)))) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (finCongr hcard) _ _ fun s ↦ ?_
    simp only [finCongr_apply, Fin.val_cast]
    ring
  rw [hreindex, Fin.sum_univ_four]
  have h0 : (eDesc 0).1 = x₃ := rfl
  have h1 : (eDesc 1).1 = x₂ := rfl
  have h2 : (eDesc 2).1 = x₁ := rfl
  have h3 : (eDesc 3).1 = x₀ := rfl
  rw [h0, h1, h2, h3]
  norm_num

private lemma kthLargest_pair_sum_of_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Fin 6 → Set Ω}
    (hprod : ∀ s : Finset (Fin 6), 1 ≤ s.card → s.card ≤ 3 →
      P.real (⋂ t ∈ s, A t) = ∏ t ∈ s, exampleProb t)
    (a b : Fin 6) (hab : a < b)
    (x₀ x₁ x₂ x₃ : Fin 6) (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hx₀ : x₀ ∉ ({a, b} : Finset (Fin 6))) (hx₁ : x₁ ∉ ({a, b} : Finset (Fin 6)))
    (hx₂ : x₂ ∉ ({a, b} : Finset (Fin 6))) (hx₃ : x₃ ∉ ({a, b} : Finset (Fin 6))) :
    (∑ s : Fin (Fintype.card {j : Fin 6 // j ∉ ({a, b} : Finset (Fin 6))}),
        kthLargestTailInterProb P A {a, b} s *
          ((2 : ℝ) / (((2 : ℝ) + ((s : ℕ) + 1)) * ((2 : ℝ) + (s : ℕ))))) =
      exampleProb a * exampleProb b *
        (exampleProb x₃ * (2 / ((2 + 1) * (2 + 0))) +
         exampleProb x₂ * (2 / ((2 + 2) * (2 + 1))) +
         exampleProb x₁ * (2 / ((2 + 3) * (2 + 2))) +
         exampleProb x₀ * (2 / ((2 + 4) * (2 + 3)))) := by
  simpa only [Nat.cast_ofNat] using
    (kthLargest_pair_sum_eq hprod {a, b} (Finset.card_pair hab.ne) x₀ x₁ x₂ x₃
        h01 h12 h23 hx₀ hx₁ hx₂ hx₃).trans (by rw [Finset.prod_pair hab.ne])

private lemma avgPermTailBound_example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Fin 6 → Set Ω}
    (hprod : ∀ s : Finset (Fin 6), 1 ≤ s.card → s.card ≤ 3 →
      P.real (⋂ t ∈ s, A t) = ∏ t ∈ s, exampleProb t) :
    avgPermTailBound P A 2 = (129023 : ℝ) / 1250000 := by
  rw [avgPermTailBound_def, sum_powersetCard2_fin6, Finset.sum_filter, Finset.sum_product]
  simp only [Fin.sum_univ_six, Fin.isValue, Nat.cast_ofNat]
  rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
    ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
    ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  rw [kthLargest_pair_sum_of_lt hprod 0 1 (by decide) 2 3 4 5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    kthLargest_pair_sum_of_lt hprod 0 2 (by decide) 1 3 4 5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    kthLargest_pair_sum_of_lt hprod 0 3 (by decide) 1 2 4 5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    kthLargest_pair_sum_of_lt hprod 0 4 (by decide) 1 2 3 5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    kthLargest_pair_sum_of_lt hprod 0 5 (by decide) 1 2 3 4 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    kthLargest_pair_sum_of_lt hprod 1 2 (by decide) 0 3 4 5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    kthLargest_pair_sum_of_lt hprod 1 3 (by decide) 0 2 4 5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    kthLargest_pair_sum_of_lt hprod 1 4 (by decide) 0 2 3 5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    kthLargest_pair_sum_of_lt hprod 1 5 (by decide) 0 2 3 4 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    kthLargest_pair_sum_of_lt hprod 2 3 (by decide) 0 1 4 5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    kthLargest_pair_sum_of_lt hprod 2 4 (by decide) 0 1 3 5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    kthLargest_pair_sum_of_lt hprod 2 5 (by decide) 0 1 3 4 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    kthLargest_pair_sum_of_lt hprod 3 4 (by decide) 0 1 2 5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    kthLargest_pair_sum_of_lt hprod 3 5 (by decide) 0 1 2 4 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    kthLargest_pair_sum_of_lt hprod 4 5 (by decide) 0 1 2 3 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
  norm_num [exampleProb]

/-- **Section 3 Example general 3-way product evaluation and bounds** (`main.tex:267-312`):
For ANY probability space `(Ω, P)` and measurable events `A : Fin 6 → Set Ω` whose $j$-way
intersections ($1 \le j \le k + 1 = 3$) factor as $P(\bigcap_{t \in s} A_t) = \prod_{t \in s}
\mathrm{exampleProb}\,t$, verifies the exact rational values of $S_1$, $S_2$, $S_3$, $S_1 - S_2$,
and all four table bounds at $r = 1, k = 2$, together with the bounding chain
$S_1 - S_2 + \mathrm{LB} \le P(X \ge 1) \le S_1 - S_2 + S_3$ (`main.tex:273`). -/
theorem example_partial_product_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Fin 6 → Set Ω} (hA : ∀ t, MeasurableSet (A t))
    (hprod : ∀ s : Finset (Fin 6), 1 ≤ s.card → s.card ≤ 3 →
      P.real (⋂ t ∈ s, A t) = ∏ t ∈ s, exampleProb t) :
    sumInterProb P A 1 = (129 : ℝ) / 100 ∧
    sumInterProb P A 2 = (277 : ℝ) / 400 ∧
    sumInterProb P A 3 = (39603 : ℝ) / 200000 ∧
    bonferroniPartialSum P A 1 2 = (239 : ℝ) / 400 ∧
    bonferroniPartialSum P A 1 3 = (159103 : ℝ) / 200000 ∧
    (∑ i ∈ Finset.Icc 1 1,
        ((2 - i).choose (1 - i) : ℝ) *
          ((((2 + 1).choose i : ℝ) / ((6 : ℕ).choose i : ℝ)) *
            sumInterProb P A (2 + 1))) = (39603 : ℝ) / 400000 ∧
    bonferroniPartialSum P A 1 2 +
      (∑ i ∈ Finset.Icc 1 1,
        ((2 - i).choose (1 - i) : ℝ) *
          ((((2 + 1).choose i : ℝ) / ((6 : ℕ).choose i : ℝ)) *
            sumInterProb P A (2 + 1))) = (278603 : ℝ) / 400000 ∧
    tailMaxInterSum P A 2 1 = (2643 : ℝ) / 25000 ∧
    bonferroniPartialSum P A 1 2 +
      tailMaxInterSum P A 2 1 = (35161 : ℝ) / 50000 ∧
    avgPermTailBound P A 2 = (129023 : ℝ) / 1250000 ∧
    bonferroniPartialSum P A 1 2 +
      avgPermTailBound P A 2 = (437949 : ℝ) / 625000 ∧
    (239 : ℝ) / 400 ≤ P.real {ω | 1 ≤ eventCount A ω} ∧
    (278603 : ℝ) / 400000 ≤ P.real {ω | 1 ≤ eventCount A ω} ∧
    (35161 : ℝ) / 50000 ≤ P.real {ω | 1 ≤ eventCount A ω} ∧
    (437949 : ℝ) / 625000 ≤ P.real {ω | 1 ≤ eventCount A ω} ∧
    P.real {ω | 1 ≤ eventCount A ω} ≤ (159103 : ℝ) / 200000 := by
  have hS1 := sumInterProb_example_1 hprod
  have hS2 := sumInterProb_example_2 hprod
  have hS3 := sumInterProb_example_3 hprod
  have hT4 := tailMaxInterSum_example hprod
  have hT5 := avgPermTailBound_example hprod
  have hB12 : bonferroniPartialSum P A 1 2 = (239 : ℝ) / 400 := by
    rw [bonferroniPartialSum_def, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    norm_num [hS1, hS2]
  have hB13 : bonferroniPartialSum P A 1 3 = (159103 : ℝ) / 200000 := by
    rw [bonferroniPartialSum_def, Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    norm_num [hS1, hS2, hS3]
  have hrem3 : (∑ i ∈ Finset.Icc 1 1,
      ((2 - i).choose (1 - i) : ℝ) *
        ((((2 + 1).choose i : ℝ) / ((6 : ℕ).choose i : ℝ)) *
          sumInterProb P A (2 + 1))) = (39603 : ℝ) / 400000 := by
    simp [hS3]; norm_num
  have hlo1 := bonferroniPartialSum_le_prob_eventCount_ge (P := P) hA (r := 1) (k := 2)
    (by decide) (by decide) (by decide)
  have hlo3 := bonferroni_benf_lower (P := P) hA (r := 1) (k := 2)
    (by decide) (by decide) (by decide) (by decide)
  have hlo4 := bonferroni_tailMax_lower (P := P) hA (r := 1) (k := 2)
    (by decide) (by decide) (by decide)
  have hlo5 := bonferroni_avgPerm_lower (P := P) hA (k := 2) (by decide) (by decide)
  have hup := prob_eventCount_ge_le_bonferroniPartialSum (P := P) hA (r := 1) (k := 3)
    (by decide) (by decide) (by decide)
  refine ⟨hS1, hS2, hS3, hB12, hB13, hrem3, ?_, hT4, ?_, hT5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [Finset.Icc_self, Finset.sum_singleton] at hlo3
    norm_num [hB12, hS3] at hlo3
    linarith
  · rw [Finset.Icc_self, Finset.sum_singleton] at hlo4
    norm_num [hB12, hT4] at hlo4
    exact hlo4
  · linarith
  · linarith

/-- **Section 3 Example independent-events witness evaluation** (`main.tex:267-312`):
Instantiates `example_partial_product_bounds` on the concrete product Bernoulli probability space
`(exampleMeasure, exampleEvent)` and records its exact union probability
$P(X \ge 1) = 1197392257 / 1562500000$. -/
theorem example_indep_model_bounds :
    exampleMeasure.real {ω | 1 ≤ eventCount exampleEvent ω} = (1197392257 : ℝ) / 1562500000 ∧
    sumInterProb exampleMeasure exampleEvent 1 = (129 : ℝ) / 100 ∧
    sumInterProb exampleMeasure exampleEvent 2 = (277 : ℝ) / 400 ∧
    sumInterProb exampleMeasure exampleEvent 3 = (39603 : ℝ) / 200000 ∧
    bonferroniPartialSum exampleMeasure exampleEvent 1 2 = (239 : ℝ) / 400 ∧
    bonferroniPartialSum exampleMeasure exampleEvent 1 3 = (159103 : ℝ) / 200000 ∧
    (∑ i ∈ Finset.Icc 1 1,
        ((2 - i).choose (1 - i) : ℝ) *
          ((((2 + 1).choose i : ℝ) / ((6 : ℕ).choose i : ℝ)) *
            sumInterProb exampleMeasure exampleEvent (2 + 1))) = (39603 : ℝ) / 400000 ∧
    bonferroniPartialSum exampleMeasure exampleEvent 1 2 +
      (∑ i ∈ Finset.Icc 1 1,
        ((2 - i).choose (1 - i) : ℝ) *
          ((((2 + 1).choose i : ℝ) / ((6 : ℕ).choose i : ℝ)) *
            sumInterProb exampleMeasure exampleEvent (2 + 1))) = (278603 : ℝ) / 400000 ∧
    tailMaxInterSum exampleMeasure exampleEvent 2 1 = (2643 : ℝ) / 25000 ∧
    bonferroniPartialSum exampleMeasure exampleEvent 1 2 +
      tailMaxInterSum exampleMeasure exampleEvent 2 1 = (35161 : ℝ) / 50000 ∧
    avgPermTailBound exampleMeasure exampleEvent 2 = (129023 : ℝ) / 1250000 ∧
    bonferroniPartialSum exampleMeasure exampleEvent 1 2 +
      avgPermTailBound exampleMeasure exampleEvent 2 = (437949 : ℝ) / 625000 := by
  obtain ⟨hS1, hS2, hS3, hB12, hB13, hrem3, hT3, hT4_rem, hT4, hT5_rem, hT5, _, _, _, _, _⟩ :=
    example_partial_product_bounds measurableSet_exampleEvent
      fun s _ _ ↦ exampleMeasure_real_biInter s
  exact ⟨exampleMeasure_real_union_all, hS1, hS2, hS3, hB12, hB13, hrem3, hT3, hT4_rem, hT4,
    hT5_rem, hT5⟩

/-- **Section 3 Example table discrepancy witness** (`main.tex:306-307`):
In the worked model (`exampleMeasure`, `exampleEvent`, which satisfies the product-intersection
assumption $P(\bigcap_{t \in s} A_t) = \prod_{t \in s} \mathrm{exampleProb}\,t$ for every
subset `s`), the printed table's Theorem 5 lower bound `0.7871` (`7871 / 10000`) strictly exceeds
the exact union probability `P(X ≥ 1) = 1197392257 / 1562500000` (`≈ 0.76633104448`), whereas
the actual Theorem 5 lower bound is `437949 / 625000` (`0.7007184`). -/
theorem example_table_thm5_counterexample :
    (∀ s : Finset (Fin 6),
      exampleMeasure.real (⋂ t ∈ s, exampleEvent t) = ∏ t ∈ s, exampleProb t) ∧
    exampleMeasure.real {ω | 1 ≤ eventCount exampleEvent ω} < (7871 : ℝ) / 10000 ∧
    bonferroniPartialSum exampleMeasure exampleEvent 1 2 +
      avgPermTailBound exampleMeasure exampleEvent 2 = (437949 : ℝ) / 625000 := by
  obtain ⟨hP, _, _, _, _, _, _, _, _, _, _, hT5_lo⟩ := example_indep_model_bounds
  exact ⟨exampleMeasure_real_biInter, by linarith, hT5_lo⟩

end Section3Example

end Papers.arxiv_2505_12243
