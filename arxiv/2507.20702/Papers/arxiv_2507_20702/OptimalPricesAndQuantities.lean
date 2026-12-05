module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Gloppen Johnsen, Lesia Mitridati,
   Jalal Kazempour, Line Roald, "Electrolyzers Bidding in Electricity Markets under Green
   Hydrogen Regulations and Uncertainty", arXiv:2507.20702, https://arxiv.org/abs/2507.20702.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20702.LinearProgramKKT

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Price and Quantity Sets from KKT Conditions

Defines the optimal day-ahead purchase quantity correspondence `Q(λ^DA)` and optimal day-ahead
price correspondence `P(p)`, proves expected-profit and Weierstrass nonemptiness, and establishes
the exact KKT characterization of `P(p)` across no-bid (`p = 0`), partial-capacity (`0 < p < P^h`),
and maximum-capacity (`p = P^h`) regimes as well as scenario breakpoints (`p = P^RES_s`).

## Main declarations

- `Papers.arxiv_2507_20702.optimalQuantities`, `optimalPrices`, `greenWeight`, `resWeight`,
  `stepPrice`.
- `Papers.arxiv_2507_20702.mem_optimalQuantities_iff_isMaxOn`,
  `Papers.arxiv_2507_20702.nonempty_optimalQuantities`.
- `Papers.arxiv_2507_20702.mem_optimalPrices_kkt_iff`,
  `Papers.arxiv_2507_20702.optimalPrices_zero_eq`,
  `Papers.arxiv_2507_20702.optimalPrices_cap_eq`,
  `Papers.arxiv_2507_20702.mem_optimalPrices_interior_iff`,
  `Papers.arxiv_2507_20702.optimalPrices_level_eq`.

## Source correspondence

Formalizes Appendix B.4 (`Conditions linking DA-prices and optimal day-ahead purchase quantity`,
`02_Methodology.tex`, lines 377–521, eqs. (21a)–(23j)) and the
vertical-segment summary of Appendix B.5 (`02_Methodology.tex`, lines 533–546, eqs. (24)–(28))
of `arXiv:2507.20702`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2507_20702

/-! ### 1. Optimal Quantities and Optimal Prices -/

/-- Set of optimal day-ahead purchase quantities `Q(λ^DA)` solving `electrolyzerLP` for a given
day-ahead price `λ^DA`. -/
def optimalQuantities {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S) (lamDA : ℝ) : Set ℝ :=
  {p | ∃ γ : Fin S → ℝ, IsLPOptimal E G lamDA (p, γ)}

/-- Set of day-ahead prices `P(p)` for which a purchase quantity `p` solves
`electrolyzerLP`. -/
def optimalPrices {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S) (p : ℝ) : Set ℝ :=
  {lamDA | ∃ γ : Fin S → ℝ, IsLPOptimal E G lamDA (p, γ)}

/-- Definitional unfolding of `optimalQuantities`. -/
theorem optimalQuantities_def {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S) (lamDA : ℝ) :
    optimalQuantities E G lamDA = {p | ∃ γ : Fin S → ℝ, IsLPOptimal E G lamDA (p, γ)} := rfl

/-- Definitional unfolding of `optimalPrices`. -/
theorem optimalPrices_def {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S) (p : ℝ) :
    optimalPrices E G p = {lamDA | ∃ γ : Fin S → ℝ, IsLPOptimal E G lamDA (p, γ)} := rfl

@[simp, grind =]
theorem mem_optimalQuantities_iff {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S)
    (lamDA p : ℝ) :
    p ∈ optimalQuantities E G lamDA ↔ ∃ γ : Fin S → ℝ, IsLPOptimal E G lamDA (p, γ) :=
  Iff.rfl

@[simp, grind =]
theorem mem_optimalPrices_iff {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S) (p lamDA : ℝ) :
    lamDA ∈ optimalPrices E G p ↔ ∃ γ : Fin S → ℝ, IsLPOptimal E G lamDA (p, γ) :=
  Iff.rfl

/-- Symmetric correspondence `p ∈ Q(λ^DA) ↔ λ^DA ∈ P(p)`. -/
theorem mem_optimalQuantities_iff_mem_optimalPrices {S : ℕ} (E : Electrolyzer)
    (G : GreenScenarios S) (lamDA p : ℝ) :
    p ∈ optimalQuantities E G lamDA ↔ lamDA ∈ optimalPrices E G p :=
  Iff.rfl

/-- Equivalence between `p ∈ Q(λ^DA)` and maximizing expected profit over `[0, P^h]`. -/
theorem mem_optimalQuantities_iff_isMaxOn {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) (lamDA p : ℝ) :
    p ∈ optimalQuantities E G lamDA ↔
      p ∈ Set.Icc 0 E.capacity ∧
      IsMaxOn (fun q ↦ expectedHydrogenValue E G q - lamDA * q) (Set.Icc 0 E.capacity) p := by
  constructor
  · rintro ⟨γ, hopt⟩
    obtain ⟨hp, hmax, _⟩ :=
      (isLPOptimal_iff_isMaxOn_expectedProfit hE hG lamDA p γ).mp hopt
    exact ⟨hp, hmax⟩
  · rintro ⟨hp, hmax⟩
    refine ⟨fun s ↦ hydrogenValue E (G.level s) p, ?_⟩
    exact (isLPOptimal_iff_isMaxOn_expectedProfit hE hG lamDA p _).mpr ⟨hp, hmax, fun _ ↦ rfl⟩

/-- Nonemptiness of `Q(λ^DA)` for every day-ahead price `λ^DA` by Weierstrass extreme-value
attainment on `[0, P^h]`. -/
theorem nonempty_optimalQuantities {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) (lamDA : ℝ) :
    (optimalQuantities E G lamDA).Nonempty := by
  have hcont : Continuous (fun q ↦ expectedHydrogenValue E G q - lamDA * q) :=
    (continuous_expectedHydrogenValue E (Electrolyzer.greenSlope_pos hE).le G).sub
      (continuous_const.mul continuous_id)
  have hne : (Set.Icc (0 : ℝ) E.capacity).Nonempty := ⟨0, ⟨le_rfl, hE.capacity_pos.le⟩⟩
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  exact ⟨p, (mem_optimalQuantities_iff_isMaxOn hE hG lamDA p).mpr ⟨hp, hmax⟩⟩

/-- Total probability mass of scenarios strictly above `p` (`∑_{s ∈ S^green(p)} ρ_s`). -/
noncomputable def greenWeight {S : ℕ} (G : GreenScenarios S) (p : ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s ↦ p < G.level s), G.prob s

/-- Definitional unfolding of `greenWeight`. -/
theorem greenWeight_def {S : ℕ} (G : GreenScenarios S) (p : ℝ) :
    greenWeight G p = ∑ s ∈ Finset.univ.filter (fun s ↦ p < G.level s), G.prob s := rfl

/-- Total probability mass of scenarios matching `p` (`∑_{s ∈ S^RES(p)} ρ_s`). -/
noncomputable def resWeight {S : ℕ} (G : GreenScenarios S) (p : ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s ↦ p = G.level s), G.prob s

/-- Definitional unfolding of `resWeight`. -/
theorem resWeight_def {S : ℕ} (G : GreenScenarios S) (p : ℝ) :
    resWeight G p = ∑ s ∈ Finset.univ.filter (fun s ↦ p = G.level s), G.prob s := rfl

/-- Step bid price associated with scenario `s`:
`η π^gray + η π^green ∑_{i ≥ s} ρ_i`. -/
noncomputable def stepPrice {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S) (s : Fin S) : ℝ :=
  E.grayValue + E.greenSlope * ∑ i ∈ Finset.univ.filter (fun i ↦ s ≤ i), G.prob i

/-- Definitional unfolding of `stepPrice`. -/
theorem stepPrice_def {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S) (s : Fin S) :
    stepPrice E G s =
      E.grayValue + E.greenSlope * ∑ i ∈ Finset.univ.filter (fun i ↦ s ≤ i), G.prob i := rfl

theorem greenWeight_nonneg {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) (p : ℝ) : 0 ≤ greenWeight G p :=
  Finset.sum_nonneg fun s _ ↦ hG.prob_nonneg s

theorem resWeight_nonneg {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) (p : ℝ) : 0 ≤ resWeight G p :=
  Finset.sum_nonneg fun s _ ↦ hG.prob_nonneg s

theorem greenWeight_add_resWeight_le_of_lt {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) {p₁ p₂ : ℝ} (hp : p₁ < p₂) :
    greenWeight G p₂ + resWeight G p₂ ≤ greenWeight G p₁ := by
  classical
  rw [greenWeight_def, resWeight_def, greenWeight_def]
  have hdisj : Disjoint (Finset.univ.filter fun s ↦ p₂ < G.level s)
      (Finset.univ.filter fun s ↦ p₂ = G.level s) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
    linarith
  rw [← Finset.sum_union hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ ↦ hG.prob_nonneg s)
  intro s hs
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  rcases hs with h | h <;> linarith

theorem sum_filter_le_eq_greenWeight_add_resWeight {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) (s : Fin S) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ s ≤ i), G.prob i =
      greenWeight G (G.level s) + resWeight G (G.level s) := by
  classical
  rw [greenWeight_def, resWeight_def]
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ G.level s < G.level i)
      (Finset.univ.filter fun i ↦ G.level s = G.level i) := by
    rw [Finset.disjoint_left]
    intro i ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    linarith
  rw [← Finset.sum_union hdisj]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl (hG.strictMono_level hlt)
    · exact Or.inr (congrArg G.level heq)
  · rintro (hlt | heq)
    · exact (hG.strictMono_level.lt_iff_lt.mp hlt).le
    · exact (hG.strictMono_level.injective heq).le

theorem stepPrice_eq_greenValue_at_first {S : ℕ} (E : Electrolyzer) {G : GreenScenarios S}
    {cap : ℝ} (hG : G.IsOrderedDist cap) :
    stepPrice E G hG.firstIdx = E.greenValue := by
  rw [stepPrice_def, Electrolyzer.greenValue_eq_grayValue_add]
  have hfilt : Finset.univ.filter (fun i : Fin S ↦ hG.firstIdx ≤ i) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.zero_le i.1
  rw [hfilt, hG.sum_prob, mul_one]

theorem stepPrice_strictAnti {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} {cap : ℝ} (hG : G.IsOrderedDist cap) :
    StrictAnti (stepPrice E G) := by
  intro s t hst
  rw [stepPrice_def, stepPrice_def]
  have hsub : Finset.univ.filter (fun i ↦ t ≤ i) ⊂ Finset.univ.filter (fun i ↦ s ≤ i) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨s, by simp, by simp [not_le.mpr hst]⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact le_trans hst.le hi
  have hlt : ∑ i ∈ Finset.univ.filter (fun i ↦ t ≤ i), G.prob i <
      ∑ i ∈ Finset.univ.filter (fun i ↦ s ≤ i), G.prob i :=
    Finset.sum_lt_sum_of_subset hsub.subset (by simp) (by simp [not_le.mpr hst])
      (hG.prob_pos s) fun i _ _ ↦ hG.prob_nonneg i
  linarith [mul_lt_mul_of_pos_left hlt (Electrolyzer.greenSlope_pos hE)]

theorem grayValue_lt_stepPrice {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} {cap : ℝ} (hG : G.IsOrderedDist cap) (s : Fin S) :
    E.grayValue < stepPrice E G s := by
  rw [stepPrice_def]
  have hpos : 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ s ≤ i), G.prob i :=
    Finset.sum_pos' (fun i _ ↦ hG.prob_nonneg i) ⟨s, by simp, hG.prob_pos s⟩
  linarith [mul_pos (Electrolyzer.greenSlope_pos hE) hpos]

/-! ### 2. Exact KKT Characterization of `P(p)` -/

/-- Unified exact KKT characterization of `optimalPrices E G p` for every `p : ℝ`. -/
theorem mem_optimalPrices_kkt_iff {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) (p lamDA : ℝ) :
    lamDA ∈ optimalPrices E G p ↔
      p ∈ Set.Icc 0 E.capacity ∧
      (p = 0 → E.grayValue + E.greenSlope * greenWeight G 0 ≤ lamDA) ∧
      (0 < p ∧ p < E.capacity →
        E.grayValue + E.greenSlope * greenWeight G p ≤ lamDA ∧
        lamDA ≤ E.grayValue + E.greenSlope * (greenWeight G p + resWeight G p)) ∧
      (p = E.capacity →
        lamDA ≤ E.grayValue + E.greenSlope * resWeight G E.capacity) := by
  have hSlope := Electrolyzer.greenSlope_pos hE
  constructor
  · rintro ⟨γ, hopt⟩
    obtain ⟨μ, hkkt⟩ := (isLPOptimal_iff_exists_isKKTPoint E G lamDA (p, γ)).mp hopt
    obtain ⟨hfeas, hμ, _, _, _, _, hstat1, hstat2⟩ :=
      (isKKTPoint_iff_paper_kkt E G lamDA p γ μ).mp hkkt
    obtain ⟨_, _, hp0, hpcap⟩ := (isFeasible_electrolyzerLP_iff E G lamDA p γ).mp hfeas
    obtain ⟨hub0, hint, hlb0, hgreen, hres, hgray⟩ :=
      kkt_multiplier_partition hE hG hkkt
    have hsplit : ∑ s : Fin S, (-μ (.green s) * E.greenValue - μ (.gray s) * E.grayValue) =
        -(E.grayValue + E.greenSlope * ∑ s, μ (.green s)) := by
      have hterm : ∀ s : Fin S,
          -μ (.green s) * E.greenValue - μ (.gray s) * E.grayValue =
            -(E.grayValue * G.prob s + E.greenSlope * μ (.green s)) := by
        intro s
        have hst := hstat2 s
        have hgray_eq : μ (.gray s) = G.prob s - μ (.green s) := by linarith
        rw [hgray_eq, Electrolyzer.greenValue_eq_grayValue_add]
        ring
      simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hG.sum_prob, mul_one]
    have hsum_green : ∑ s : Fin S, μ (.green s) =
        greenWeight G p + ∑ s ∈ Finset.univ.filter (fun s ↦ p = G.level s), μ (.green s) := by
      classical
      have huniv : Finset.univ = Finset.univ.filter (fun s : Fin S ↦ p < G.level s) ∪
          Finset.univ.filter (fun s : Fin S ↦ p = G.level s) ∪
          Finset.univ.filter (fun s : Fin S ↦ G.level s < p) := by
        ext s
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy p (G.level s) with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have hd1 : Disjoint (Finset.univ.filter fun s : Fin S ↦ p < G.level s)
          (Finset.univ.filter fun s : Fin S ↦ p = G.level s) := by
        rw [Finset.disjoint_left]; intro s ha hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; linarith
      have hd2 : Disjoint (Finset.univ.filter (fun s : Fin S ↦ p < G.level s) ∪
            Finset.univ.filter (fun s : Fin S ↦ p = G.level s))
          (Finset.univ.filter fun s : Fin S ↦ G.level s < p) := by
        rw [Finset.disjoint_left]; intro s ha hb
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        rcases ha with h | h <;> linarith
      conv_lhs => rw [huniv, Finset.sum_union hd2, Finset.sum_union hd1]
      have h1 : ∑ s ∈ Finset.univ.filter (fun s ↦ p < G.level s), μ (.green s) =
          greenWeight G p :=
        Finset.sum_congr rfl fun s hs ↦ (hgreen s (Finset.mem_filter.mp hs).2).2
      have h3 : ∑ s ∈ Finset.univ.filter (fun s ↦ G.level s < p), μ (.green s) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ (hgray s (Finset.mem_filter.mp hs).2).1
      rw [h1, h3, add_zero]
    have hlam_eq : lamDA - μ .lb + μ .ub =
        E.grayValue + E.greenSlope *
          (greenWeight G p + ∑ s ∈ Finset.univ.filter (fun s ↦ p = G.level s), μ (.green s)) := by
      rw [hsum_green] at hsplit
      linarith [hstat1, hsplit]
    have hres_lo : 0 ≤ ∑ s ∈ Finset.univ.filter (fun s ↦ p = G.level s), μ (.green s) :=
      Finset.sum_nonneg fun s _ ↦ hμ (.green s)
    have hres_hi : ∑ s ∈ Finset.univ.filter (fun s ↦ p = G.level s), μ (.green s) ≤
        resWeight G p := by
      rw [resWeight_def]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      obtain ⟨_, hmg, hsum⟩ := hres s (Finset.mem_filter.mp hs).2
      linarith
    refine ⟨⟨hp0, hpcap⟩, ?_, ?_, ?_⟩
    · intro hp_eq
      rw [hub0 hp_eq, add_zero, mul_add] at hlam_eq
      have hlb_nn := hμ .lb
      have hmul := mul_nonneg hSlope.le hres_lo
      rw [hp_eq] at hmul hlam_eq
      linarith
    · intro hpin
      obtain ⟨hlb_eq, hub_eq⟩ := hint hpin
      rw [hlb_eq, hub_eq, sub_zero, add_zero, mul_add] at hlam_eq
      have hmul_lo : E.greenSlope * greenWeight G p ≤
          E.greenSlope * greenWeight G p +
            E.greenSlope * ∑ s ∈ Finset.univ.filter (fun s ↦ p = G.level s), μ (.green s) := by
        linarith [mul_nonneg hSlope.le hres_lo]
      have hmul_hi :
          E.greenSlope * ∑ s ∈ Finset.univ.filter (fun s ↦ p = G.level s), μ (.green s) ≤
            E.greenSlope * resWeight G p :=
        mul_le_mul_of_nonneg_left hres_hi hSlope.le
      rw [mul_add]
      exact ⟨by linarith, by linarith⟩
    · intro hp_eq
      rw [hlb0 hp_eq, sub_zero] at hlam_eq
      have hgreen_zero : greenWeight G E.capacity = 0 := by
        rw [greenWeight_def]
        exact Finset.sum_eq_zero fun s hs ↦
          absurd (hG.level_le s) (not_le.mpr (Finset.mem_filter.mp hs).2)
      rw [hp_eq] at hres_hi
      rw [hp_eq, hgreen_zero, zero_add] at hlam_eq
      have hub_nn := hμ .ub
      have hmul := mul_le_mul_of_nonneg_left hres_hi hSlope.le
      linarith
  · rintro ⟨⟨hp0, hpcap⟩, h0, hint, hcap⟩
    classical
    let γ : Fin S → ℝ := fun s ↦ hydrogenValue E (G.level s) p
    refine ⟨γ, (isLPOptimal_iff_exists_isKKTPoint E G lamDA (p, γ)).mpr ?_⟩
    have hfeas : (electrolyzerLP E G lamDA).IsFeasible (p, γ) := by
      rw [isFeasible_electrolyzerLP_iff]
      refine ⟨fun s ↦ ?_, fun s ↦ ?_, hp0, hpcap⟩
      · dsimp [γ]; rw [hydrogenValue_eq_min hSlope.le, greenPiece_def]; exact min_le_left _ _
      · dsimp [γ]; rw [hydrogenValue_eq_min hSlope.le, grayPiece_def]; exact min_le_right _ _
    have buildKKT (α μlb μub : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlb_nn : 0 ≤ μlb)
        (hub_nn : 0 ≤ μub) (hlb_cs : -p * μlb = 0) (hub_cs : (p - E.capacity) * μub = 0)
        (hbal : lamDA - μlb + μub =
          E.grayValue + E.greenSlope * (greenWeight G p + α * resWeight G p)) :
        ∃ μ, (electrolyzerLP E G lamDA).IsKKTPoint (p, γ) isEmptyElim μ := by
      let μgreen : Fin S → ℝ := fun s ↦
        if p < G.level s then G.prob s else if p = G.level s then α * G.prob s else 0
      let μ : ElectrolyzerIneq S → ℝ := fun j ↦ match j with
        | .green s => μgreen s
        | .gray s => G.prob s - μgreen s
        | .lb => μlb
        | .ub => μub
      refine ⟨μ, (isKKTPoint_iff_paper_kkt E G lamDA p γ μ).mpr ⟨hfeas, ?_, ?_, ?_, hlb_cs,
        hub_cs, ?_, ?_⟩⟩
      · intro j
        cases j with
        | green s =>
          dsimp [μ, μgreen]
          split_ifs
          · exact hG.prob_nonneg s
          · exact mul_nonneg hα0 (hG.prob_nonneg s)
          · exact le_rfl
        | gray s =>
          dsimp [μ, μgreen]
          split_ifs
          · simp
          · nlinarith [hG.prob_nonneg s]
          · rw [sub_zero]; exact hG.prob_nonneg s
        | lb => exact hlb_nn
        | ub => exact hub_nn
      · intro s
        dsimp [μ, μgreen, γ]
        split_ifs with hlt heq
        · rw [hydrogenValue_of_le hlt.le, greenPiece_def]; ring
        · rw [hydrogenValue_of_le heq.le, greenPiece_def]; ring
        · ring
      · intro s
        dsimp [μ, μgreen, γ]
        split_ifs with hlt heq
        · ring
        · rw [hydrogenValue_of_le heq.le, greenPiece_def,
            Electrolyzer.greenValue_eq_grayValue_add, heq]
          ring
        · have hgt : G.level s < p := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          rw [hydrogenValue_of_lt hgt, grayPiece_def]; ring
      · have hterm : ∀ s : Fin S,
            -μ (.green s) * E.greenValue - μ (.gray s) * E.grayValue =
              -(E.grayValue * G.prob s + E.greenSlope * μgreen s) := by
          intro s
          dsimp [μ]
          rw [Electrolyzer.greenValue_eq_grayValue_add]
          ring
        have hsum_green : ∑ s : Fin S, μgreen s = greenWeight G p + α * resWeight G p := by
          have huniv : Finset.univ = Finset.univ.filter (fun s : Fin S ↦ p < G.level s) ∪
              Finset.univ.filter (fun s : Fin S ↦ p = G.level s) ∪
              Finset.univ.filter (fun s : Fin S ↦ G.level s < p) := by
            ext s
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
            rcases lt_trichotomy p (G.level s) with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
          have hd1 : Disjoint (Finset.univ.filter fun s : Fin S ↦ p < G.level s)
              (Finset.univ.filter fun s : Fin S ↦ p = G.level s) := by
            rw [Finset.disjoint_left]; intro s ha hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; linarith
          have hd2 : Disjoint (Finset.univ.filter (fun s : Fin S ↦ p < G.level s) ∪
                Finset.univ.filter (fun s : Fin S ↦ p = G.level s))
              (Finset.univ.filter fun s : Fin S ↦ G.level s < p) := by
            rw [Finset.disjoint_left]; intro s ha hb
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            rcases ha with h | h <;> linarith
          conv_lhs => rw [huniv, Finset.sum_union hd2, Finset.sum_union hd1]
          have hs1 : ∑ s ∈ Finset.univ.filter (fun s ↦ p < G.level s), μgreen s =
              greenWeight G p := by
            rw [greenWeight_def]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hlt : p < G.level s := (Finset.mem_filter.mp hs).2
            simp [μgreen, hlt]
          have hs2 : ∑ s ∈ Finset.univ.filter (fun s ↦ p = G.level s), μgreen s =
              α * resWeight G p := by
            rw [resWeight_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have heq : p = G.level s := (Finset.mem_filter.mp hs).2
            simp [μgreen, heq]
          have hs3 : ∑ s ∈ Finset.univ.filter (fun s ↦ G.level s < p), μgreen s = 0 := by
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            have hgt : G.level s < p := (Finset.mem_filter.mp hs).2
            simp [μgreen, not_lt.mpr hgt.le, ne_of_gt hgt]
          rw [hs1, hs2, hs3, add_zero]
        simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          hG.sum_prob, mul_one, hsum_green]
        linarith
      · intro s; dsimp [μ]; ring
    rcases eq_or_lt_of_le hp0 with hp_zero | hp_pos
    · subst hp_zero
      have hlo := h0 rfl
      exact buildKKT 0 (lamDA - (E.grayValue + E.greenSlope * greenWeight G 0)) 0
        le_rfl zero_le_one (sub_nonneg.mpr hlo) le_rfl (by ring) (by ring) (by ring)
    · rcases eq_or_lt_of_le hpcap with hp_cap | hp_lt_cap
      · subst hp_cap
        have hhi := hcap rfl
        have hgreen_zero : greenWeight G E.capacity = 0 := by
          rw [greenWeight_def]
          exact Finset.sum_eq_zero fun s hs ↦
            absurd (hG.level_le s) (not_le.mpr (Finset.mem_filter.mp hs).2)
        exact buildKKT 1 0 (E.grayValue + E.greenSlope * resWeight G E.capacity - lamDA)
          zero_le_one le_rfl le_rfl (sub_nonneg.mpr hhi) (by ring) (by ring)
          (by rw [hgreen_zero, zero_add, one_mul]; ring)
      · obtain ⟨hlo, hhi⟩ := hint ⟨hp_pos, hp_lt_cap⟩
        rcases eq_or_lt_of_le (resWeight_nonneg hG p) with hr0 | hrpos
        · exact buildKKT 0 0 0 le_rfl zero_le_one le_rfl le_rfl (by ring) (by ring)
            (by rw [← hr0] at hhi; rw [← hr0, zero_mul, add_zero, add_zero]; linarith)
        · let α : ℝ :=
            (lamDA - (E.grayValue + E.greenSlope * greenWeight G p)) /
              (E.greenSlope * resWeight G p)
          have hden : 0 < E.greenSlope * resWeight G p := mul_pos hSlope hrpos
          have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hlo) hden.le
          have hα1 : α ≤ 1 := (div_le_one hden).mpr (by linarith)
          have hbal : lamDA - 0 + 0 =
              E.grayValue + E.greenSlope * (greenWeight G p + α * resWeight G p) := by
            have hmul : α * (E.greenSlope * resWeight G p) =
                lamDA - (E.grayValue + E.greenSlope * greenWeight G p) :=
              div_mul_cancel₀ _ hden.ne'
            linarith
          exact buildKKT α 0 0 hα0 hα1 le_rfl le_rfl (by ring) (by ring) hbal

/-- No-bid optimal price range `P(p^DA = 0)` across boundary cases `P_1 = 0` and `P_1 > 0`. -/
theorem optimalPrices_zero_eq {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) :
    optimalPrices E G 0 =
      if G.level hG.firstIdx = 0
      then Set.Ici (E.grayValue + E.greenSlope * (1 - G.prob hG.firstIdx))
      else Set.Ici E.greenValue := by
  ext lamDA
  rw [mem_optimalPrices_kkt_iff hE hG]
  have hcap := hE.capacity_pos
  have hp0 : (0 : ℝ) ∈ Set.Icc 0 E.capacity := ⟨le_rfl, hcap.le⟩
  have hfalse : ¬ (0 < (0 : ℝ) ∧ (0 : ℝ) < E.capacity) := fun h ↦ lt_irrefl 0 h.1
  have hne : (0 : ℝ) ≠ E.capacity := hcap.ne
  simp only [hp0, true_and, hfalse, IsEmpty.forall_iff, hne]
  split_ifs with hfirst
  · have hgw : greenWeight G 0 = 1 - G.prob hG.firstIdx := by
      rw [greenWeight_def]
      have hfilt : Finset.univ.filter (fun s : Fin S ↦ 0 < G.level s) =
          Finset.univ \ {hG.firstIdx} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_singleton]
        constructor
        · intro hs heq; rw [heq, hfirst] at hs; exact lt_irrefl 0 hs
        · intro hne_idx
          have hpos_idx : hG.firstIdx < s :=
            lt_of_le_of_ne (Nat.zero_le s.1) (Ne.symm hne_idx)
          simpa [hfirst] using hG.strictMono_level hpos_idx
      rw [hfilt, Finset.sum_sdiff_eq_sub (Finset.subset_univ _), Finset.sum_singleton,
        hG.sum_prob]
    simp [hgw]
  · have hgw : greenWeight G 0 = 1 := by
      rw [greenWeight_def]
      have hpos0 : 0 < G.level hG.firstIdx :=
        lt_of_le_of_ne (hG.level_nonneg hG.firstIdx) (Ne.symm hfirst)
      have hfilt : Finset.univ.filter (fun s : Fin S ↦ 0 < G.level s) = Finset.univ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_of_lt_of_le hpos0 (hG.firstIdx_level_le s)
      rw [hfilt, hG.sum_prob]
    simp [hgw, Electrolyzer.greenValue_eq_grayValue_add]

/-- Maximum-capacity optimal price range `P(p^DA = P^h)` across boundary cases `P_S = P^h` and
`P_S < P^h`. -/
theorem optimalPrices_cap_eq {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) :
    optimalPrices E G E.capacity =
      if G.level hG.lastIdx = E.capacity
      then Set.Iic (E.grayValue + E.greenSlope * G.prob hG.lastIdx)
      else Set.Iic E.grayValue := by
  ext lamDA
  rw [mem_optimalPrices_kkt_iff hE hG]
  have hcap := hE.capacity_pos
  have hpc : E.capacity ∈ Set.Icc 0 E.capacity := ⟨hcap.le, le_rfl⟩
  have hfalse : ¬ (0 < E.capacity ∧ E.capacity < E.capacity) := fun h ↦ lt_irrefl _ h.2
  have hne : E.capacity ≠ 0 := hcap.ne'
  simp only [hpc, true_and, hfalse, IsEmpty.forall_iff, hne]
  split_ifs with hlast
  · have hrw : resWeight G E.capacity = G.prob hG.lastIdx := by
      rw [resWeight_def]
      have hfilt : Finset.univ.filter (fun s : Fin S ↦ E.capacity = G.level s) =
          {hG.lastIdx} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; exact hG.strictMono_level.injective (h.symm.trans hlast.symm)
        · rintro rfl; exact hlast.symm
      rw [hfilt, Finset.sum_singleton]
    simp [hrw]
  · have hrw : resWeight G E.capacity = 0 := by
      rw [resWeight_def]
      have hlt_last : G.level hG.lastIdx < E.capacity :=
        lt_of_le_of_ne (hG.level_le hG.lastIdx) hlast
      have hfilt : Finset.univ.filter (fun s : Fin S ↦ E.capacity = G.level s) = ∅ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact ne_of_gt (lt_of_le_of_lt (hG.level_le_lastIdx s) hlt_last)
      rw [hfilt, Finset.sum_empty]
    simp [hrw]

/-- Partial-capacity optimal price interval `P(p)` for `0 < p < P^h`. -/
theorem mem_optimalPrices_interior_iff {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 E.capacity) (lamDA : ℝ) :
    lamDA ∈ optimalPrices E G p ↔
      E.grayValue + E.greenSlope * greenWeight G p ≤ lamDA ∧
      lamDA ≤ E.grayValue + E.greenSlope * (greenWeight G p + resWeight G p) := by
  rw [mem_optimalPrices_kkt_iff hE hG]
  have hp_icc : p ∈ Set.Icc 0 E.capacity := ⟨hp.1.le, hp.2.le⟩
  simp [hp_icc, hp.1.ne', hp.2.ne, hp.1, hp.2]

/-- Optimal price interval at a scenario breakpoint `p = P^RES_s` with `0 < P^RES_s < P^h`. -/
theorem optimalPrices_level_eq {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) {s : Fin S}
    (hs : G.level s ∈ Set.Ioo 0 E.capacity) :
    optimalPrices E G (G.level s) =
      Set.Icc (E.grayValue + E.greenSlope * greenWeight G (G.level s)) (stepPrice E G s) := by
  ext lamDA
  rw [mem_optimalPrices_interior_iff hE hG hs, stepPrice_def,
    sum_filter_le_eq_greenWeight_add_resWeight hG s]
  rfl

end Papers.arxiv_2507_20702
