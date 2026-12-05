module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import Papers.arxiv_2511_13564.CaseTwoUpward
import Mathlib.Tactic.FinCases

/-!
# Case II Step 2: Downward Twist and Hostile Configuration (Section 2.5)

Formalization of Step 2 of Section 2.5 (`\label{sec:caseII}`, lines 997–1197) of
Erdős–Lippner–Nevo–Soukup under standard Lean axioms: defines $R_0^\star = R_0 \cup R_i^0$ and
$R_N^\star = R_\infty \cup R_i^1$, establishes `\label{eq:R01}` and `\label{eq:RN}` on $G^\star$,
maintains the downward-twist invariant `CaseTwoInv` (guaranteeing `\label{eq:x}` and Lemma
2.19), proves existence of a terminal graph $G_m$, verifies Lemma 2.20 for $R_K =
\Gamma_{G_m}(R_N^\star) \cap R_0^\star$ and
Lemma 2.21 producing a hostile configuration in $G_m$, and provides
concrete `[Nontrivial]` witnesses on `Fin 8`.

## Main declarations

* `Papers.arxiv_2511_13564.caseTwoR0Star`, `Papers.arxiv_2511_13564.caseTwoRNStar`:
  Step 2 refined sets $R_0^\star$ and $R_N^\star$.
* `Papers.arxiv_2511_13564.caseTwoUpwardGraph_adj_jmsK_of_mem_caseTwoR0Star`,
  `Papers.arxiv_2511_13564.caseTwoUpwardGraph_isIndepSet_caseTwoRNStar`: Equations
  `\label{eq:R01}` and `\label{eq:RN}`.
* `Papers.arxiv_2511_13564.CaseTwoInv`, `Papers.arxiv_2511_13564.exists_caseTwo_terminal`:
  Step 2 downward-twist invariant, and terminal graph $G_m$.
* `Papers.arxiv_2511_13564.caseTwo_depressSeq_mem_simpleRegion_of_inv`: Lemma 2.19.
* `Papers.arxiv_2511_13564.caseTwoRK`, `Papers.arxiv_2511_13564.caseTwoRK_subset_refinedR0`,
  `Papers.arxiv_2511_13564.caseTwoRK_adj_caseTwoR0Star`: Lemma 2.20.
* `Papers.arxiv_2511_13564.isHostileConfiguration_caseTwo_terminal`,
  `Papers.arxiv_2511_13564.exists_caseTwo_terminal_hostile`: Lemma 2.21
  and full Case II hostile-configuration conclusion.
* `Papers.arxiv_2511_13564.caseTwo_fin8_witness`,
  `Papers.arxiv_2511_13564.caseTwo_nontrivial_step1_step2_fin8_witness`: concrete
  `[Nontrivial]` witnesses on `Fin 8`.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`, lines 997–1197):
* Equations `\label{eq:R01}` and `\label{eq:RN}` (lines 1013–1026):
  `caseTwoUpwardGraph_adj_jmsK_of_mem_caseTwoR0Star`,
  `caseTwoUpwardGraph_isIndepSet_caseTwoRNStar`.
* Downward twist and `\label{eq:x}` (lines 1028–1039): `CaseTwoInv`,
  `CaseTwoInv.mem_refinedR0_of_adj`, `exists_caseTwo_terminal`.
* Lemma 2.19 (`\label{lm:marad}`, lines 1041–1089):
  `caseTwo_depressSeq_mem_simpleRegion_of_inv`.
* Lemma 2.20 (`\label{lm:observe}`, lines 1100–1124): `caseTwoRK`,
  `caseTwoRK_subset_refinedR0`, `caseTwoRK_adj_caseTwoR0Star`.
* Lemma 2.21 (`\label{lm:dream-2}`, lines 1170–1195):
  `isHostileConfiguration_caseTwo_terminal`, `exists_caseTwo_terminal_hostile`.

## Formalization Notes

None. (In the proof of Lemma 2.19 in `p-stable-final.tex`, `R_0` is written for `R_0^\star` on
lines 1061 and 1069 and `(v_j, z_\ell)` for `(v_j, d)` on line 1072; the formal proof verifies
the exact bound on `R_0^\star` via case analysis on `caseTwoParent G p q vᵢ z`.)
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Step 2 sets $R_0^\star$, $R_N^\star$ and downward-twist invariant -/

section StepTwoDownward

private lemma ne_of_disj {α : Type*} {A B : Finset α} (h : Disjoint A B) {a b : α}
    (ha : a ∈ A) (hb : b ∈ B) : a ≠ b :=
  fun hab ↦ Finset.disjoint_left.mp h ha (hab ▸ hb)

private lemma sym2_ne_of_mem_disj {α : Type*} {A B : Finset α} (h : Disjoint A B)
    {a b c d : α} (ha : a ∈ A) (hc : c ∈ B) (hd : d ∈ B) : s(a, b) ≠ s(c, d) := fun heq ↦ by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    exact Finset.disjoint_left.mp h ha (by assumption)

/-- The expanded complete-to-`K` remainder `R₀^⋆ = refinedR0 G p q ∪ caseTwoRi0 G p q vᵢ`. -/
noncomputable def caseTwoR0Star {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    Finset (Fin n) :=
  refinedR0 G p q ∪ caseTwoRi0 G p q vᵢ

/-- Definitional equation for `caseTwoR0Star`. -/
theorem caseTwoR0Star_def {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    caseTwoR0Star G p q vᵢ = refinedR0 G p q ∪ caseTwoRi0 G p q vᵢ := by rfl

/-- Membership in `caseTwoR0Star G p q vᵢ`. -/
@[simp, grind =]
theorem mem_caseTwoR0Star_iff {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ u : Fin n} :
    u ∈ caseTwoR0Star G p q vᵢ ↔ u ∈ refinedR0 G p q ∨ u ∈ caseTwoRi0 G p q vᵢ :=
  Finset.mem_union

/-- `caseTwoR0Star G p q vᵢ ⊆ jmsR G p q`. -/
theorem caseTwoR0Star_subset_jmsR {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    caseTwoR0Star G p q vᵢ ⊆ jmsR G p q :=
  Finset.union_subset (refinedR0_subset_jmsR G p q)
    (fun _ h ↦ refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ h))

/-- The expanded non-adjacent remainder `R_N^⋆ = refinedRInf G p q ∪ caseTwoRi1 G p q vᵢ`. -/
noncomputable def caseTwoRNStar {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    Finset (Fin n) :=
  refinedRInf G p q ∪ caseTwoRi1 G p q vᵢ

/-- Definitional equation for `caseTwoRNStar`. -/
theorem caseTwoRNStar_def {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    caseTwoRNStar G p q vᵢ = refinedRInf G p q ∪ caseTwoRi1 G p q vᵢ := by rfl

/-- Membership in `caseTwoRNStar G p q vᵢ`. -/
@[simp, grind =]
theorem mem_caseTwoRNStar_iff {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ u : Fin n} :
    u ∈ caseTwoRNStar G p q vᵢ ↔ u ∈ refinedRInf G p q ∨ u ∈ caseTwoRi1 G p q vᵢ :=
  Finset.mem_union

/-- `caseTwoRNStar G p q vᵢ ⊆ jmsR G p q`. -/
theorem caseTwoRNStar_subset_jmsR {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    caseTwoRNStar G p q vᵢ ⊆ jmsR G p q :=
  Finset.union_subset (refinedRInf_subset_jmsR G p q)
    (fun _ h ↦ refinedRi_subset_jmsR G p q vᵢ (caseTwoRi1_subset_refinedRi G p q vᵢ h))

/-- `caseTwoR0Star G p q vᵢ` and `caseTwoRNStar G p q vᵢ` are disjoint. -/
theorem disjoint_caseTwoR0Star_caseTwoRNStar {n : ℕ} (G : SimpleGraph (Fin n))
    (p q vᵢ : Fin n) : Disjoint (caseTwoR0Star G p q vᵢ) (caseTwoRNStar G p q vᵢ) := by
  refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ?_,
    Finset.disjoint_union_right.mpr ?_⟩
  · exact ⟨disjoint_refinedR0_refinedRInf G p q,
      (disjoint_refinedR0_refinedRi G p q vᵢ).mono_right (caseTwoRi1_subset_refinedRi G p q vᵢ)⟩
  · exact ⟨(disjoint_refinedRi_refinedRInf G p q vᵢ).mono_left
        (caseTwoRi0_subset_refinedRi G p q vᵢ),
      (disjoint_caseTwoRi1_caseTwoRi0 G p q vᵢ).symm⟩

/-- Partition `caseTwoR0Star G p q vᵢ ∪ caseTwoRNStar G p q vᵢ = jmsR G p q` when `refinedRi`
contains an edge. -/
theorem caseTwoR0Star_union_caseTwoRNStar {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ : Fin n}
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) (hvᵢK : vᵢ ∈ jmsK G p)
    (hRi_adj : ∃ a ∈ refinedRi G p q vᵢ, ∃ b ∈ refinedRi G p q vᵢ, G.Adj a b) :
    caseTwoR0Star G p q vᵢ ∪ caseTwoRNStar G p q vᵢ = jmsR G p q := by
  rw [caseTwo_jmsR_eq_of_adj_refinedRi hnb hno11 hvᵢK hRi_adj, caseTwoR0Star_def,
    caseTwoRNStar_def, ← caseTwoRi1_union_caseTwoRi0 G p q vᵢ]
  ext x; simp only [Finset.mem_union]; tauto

/-- Every vertex in `caseTwoR0Star G p q vᵢ` is adjacent in `caseTwoUpwardGraph G p q vᵢ` to
every vertex of `jmsK G p`. -/
theorem caseTwoUpwardGraph_adj_jmsK_of_mem_caseTwoR0Star {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q vᵢ w k : Fin n} (hw : w ∈ caseTwoR0Star G p q vᵢ) (hk : k ∈ jmsK G p) :
    (caseTwoUpwardGraph G p q vᵢ).Adj w k := by
  rcases mem_caseTwoR0Star_iff.mp hw with hw0 | hwi0
  · have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
    have hwR : w ∈ jmsR G p q := refinedR0_subset_jmsR G p q hw0
    have hwk_ne : w ≠ k := ne_of_disj hKR.symm hwR hk
    have hwk_adj : G.Adj w k := mem_jmsX_iff.mp ((mem_refinedR0_iff.mp hw0).2 hk)
    rw [caseTwoUpwardGraph_adj]
    refine ⟨hwk_ne, Or.inl ⟨hwk_adj, fun y hy heq ↦ ?_⟩⟩
    have hdisj := disjoint_refinedR0_refinedRi G p q vᵢ
    have hyRi := caseTwoRi0_subset_refinedRi G p q vᵢ hy
    have hpyRi := caseTwoParent_mem_refinedRi hy
    rcases Sym2.eq_iff.mp heq with ⟨hwy, _⟩ | ⟨hwpy, _⟩
    · exact Finset.disjoint_left.mp hdisj hw0 (hwy ▸ hyRi)
    · exact Finset.disjoint_left.mp hdisj hw0 (hwpy ▸ hpyRi)
  · exact caseTwoUpwardGraph_adj_jmsK_of_mem_caseTwoRi0 hwi0 hk

/-- Equation `E(G^⋆) ∩ [R_N^⋆]^2 = ∅`: `caseTwoRNStar G p q vᵢ` is an independent set in
`caseTwoUpwardGraph G p q vᵢ`. -/
theorem caseTwoUpwardGraph_isIndepSet_caseTwoRNStar {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q vᵢ : Fin n} (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) (hvᵢK : vᵢ ∈ jmsK G p) :
    (caseTwoUpwardGraph G p q vᵢ).IsIndepSet (caseTwoRNStar G p q vᵢ : Set (Fin n)) := by
  intro a ha b hb hne hadj
  rw [Finset.mem_coe, mem_caseTwoRNStar_iff] at ha hb
  have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
  have haR : a ∈ jmsR G p q := caseTwoRNStar_subset_jmsR G p q vᵢ (mem_caseTwoRNStar_iff.mpr ha)
  have hbR : b ∈ jmsR G p q := caseTwoRNStar_subset_jmsR G p q vᵢ (mem_caseTwoRNStar_iff.mpr hb)
  have hG_ab : G.Adj a b := by
    rw [caseTwoUpwardGraph_adj] at hadj
    rcases hadj.2 with ⟨h, _⟩ | ⟨y, _, heq⟩
    · exact h
    · exact False.elim ((sym2_ne_of_mem_disj hKR hvᵢK haR hbR) (Sym2.eq_swap ▸ heq.symm))
  rcases ha with haInf | ha1 <;> rcases hb with hbInf | hb1
  · exact isIndepSet_refinedRInf hnb hno11 haInf hbInf hne hG_ab
  · exact not_adj_refinedRi_refinedRInf hnb hno11 (caseTwoRi1_subset_refinedRi G p q vᵢ hb1) haInf
      hG_ab.symm
  · exact not_adj_refinedRi_refinedRInf hnb hno11 (caseTwoRi1_subset_refinedRi G p q vᵢ ha1) hbInf
      hG_ab
  · exact caseTwoUpwardGraph_not_adj_caseTwoRi1 hvᵢK
      (caseTwoRi1_subset_refinedRi G p q vᵢ ha1) hb1 hadj

/-- In `caseTwoUpwardGraph G p q vᵢ`, there are no edges between `caseTwoRi0 G p q vᵢ` and
`caseTwoRNStar G p q vᵢ`. -/
theorem caseTwoUpwardGraph_not_adj_caseTwoRi0_caseTwoRNStar {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q vᵢ x y : Fin n} (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) (hvᵢK : vᵢ ∈ jmsK G p)
    (hx : x ∈ caseTwoRi0 G p q vᵢ) (hy : y ∈ caseTwoRNStar G p q vᵢ) :
    ¬ (caseTwoUpwardGraph G p q vᵢ).Adj x y := by
  rcases mem_caseTwoRNStar_iff.mp hy with hyInf | hy1
  · have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
    have hy_notRi : y ∉ refinedRi G p q vᵢ :=
      Finset.disjoint_right.mp (disjoint_refinedRi_refinedRInf G p q vᵢ) hyInf
    have hyv : y ≠ vᵢ := ne_of_disj hKR.symm (refinedRInf_subset_jmsR G p q hyInf) hvᵢK
    have hnb_y := caseTwoUpwardGraph_neighborSet_of_notMem (G := G) (p := p) (q := q) hy_notRi hyv
    intro hadj
    have hG_adj : G.Adj x y := by
      have : x ∈ (caseTwoUpwardGraph G p q vᵢ).neighborSet y := hadj.symm
      rw [hnb_y] at this; exact this.symm
    exact not_adj_refinedRi_refinedRInf hnb hno11 (caseTwoRi0_subset_refinedRi G p q vᵢ hx) hyInf
      hG_adj
  · exact caseTwoUpwardGraph_not_adj_caseTwoRi1 hvᵢK (caseTwoRi0_subset_refinedRi G p q vᵢ hx) hy1

end StepTwoDownward

/-! ### Step 2 downward-twist process, invariant, and degree preservation -/

section DownwardTwist

private lemma sym2_ne_of_adj_of_not_adj {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hcd : ¬ G.Adj c d) : s(a, b) ≠ s(c, d) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hcd hab; exact hcd hab.symm]

/-- A single Step 2 downward-twist hinge-flip `(x, y) ⇒ (x, z)` from `G'` to `G''`, where
`x ≠ z ∈ caseTwoR0Star G p q vᵢ`, `y ∈ caseTwoRNStar G p q vᵢ`, `G'.Adj x y`, and
`¬ G'.Adj x z`. -/
def IsCaseTwoDownwardTwistStep {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n)
    (G' G'' : SimpleGraph (Fin n)) : Prop :=
  ∃ x ∈ caseTwoR0Star G p q vᵢ, ∃ z ∈ caseTwoR0Star G p q vᵢ,
    ∃ y ∈ caseTwoRNStar G p q vᵢ, x ≠ z ∧ G'.Adj x y ∧ ¬ G'.Adj x z ∧ G'' = hingeFlip G' x y z

/-- Definitional equation for `IsCaseTwoDownwardTwistStep`. -/
theorem isCaseTwoDownwardTwistStep_def {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n)
    (G' G'' : SimpleGraph (Fin n)) :
    IsCaseTwoDownwardTwistStep G p q vᵢ G' G'' =
      (∃ x ∈ caseTwoR0Star G p q vᵢ, ∃ z ∈ caseTwoR0Star G p q vᵢ,
        ∃ y ∈ caseTwoRNStar G p q vᵢ,
        x ≠ z ∧ G'.Adj x y ∧ ¬ G'.Adj x z ∧ G'' = hingeFlip G' x y z) := by
  rfl

/-- Characterization of `IsCaseTwoDownwardTwistStep`. -/
@[simp, grind =]
theorem isCaseTwoDownwardTwistStep_iff {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n)
    (G' G'' : SimpleGraph (Fin n)) :
    IsCaseTwoDownwardTwistStep G p q vᵢ G' G'' ↔
      ∃ x ∈ caseTwoR0Star G p q vᵢ, ∃ z ∈ caseTwoR0Star G p q vᵢ,
        ∃ y ∈ caseTwoRNStar G p q vᵢ,
        x ≠ z ∧ G'.Adj x y ∧ ¬ G'.Adj x z ∧ G'' = hingeFlip G' x y z := by
  rfl

/-- `G_m` is reachable from `G₀` by a finite sequence of Step 2 downward-twist hinge-flips
relative to `(G, p, q, vᵢ)`. -/
inductive IsCaseTwoDownwardTwist {n : ℕ} (G₀ G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    SimpleGraph (Fin n) → Prop
  /-- Zero-step base case: `G₀` is reachable from itself. -/
  | refl : IsCaseTwoDownwardTwist G₀ G p q vᵢ G₀
  /-- One-step extension along a valid Step 2 downward-twist step. -/
  | step {G' G'' : SimpleGraph (Fin n)} :
      IsCaseTwoDownwardTwist G₀ G p q vᵢ G' →
      IsCaseTwoDownwardTwistStep G p q vᵢ G' G'' →
      IsCaseTwoDownwardTwist G₀ G p q vᵢ G''

/-- Step 2 downward-twist invariant satisfied by all intermediate graphs `G'` obtained from
`caseTwoUpwardGraph G p q vᵢ` by downward twists on `caseTwoR0Star × caseTwoRNStar`. -/
def CaseTwoInv {n : ℕ} (c₁ c₂ : ℕ) (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n)
    (G' : SimpleGraph (Fin n)) : Prop :=
  (∀ u v, u ∉ jmsR G p q ∨ v ∉ jmsR G p q →
    (G'.Adj u v ↔ (caseTwoUpwardGraph G p q vᵢ).Adj u v)) ∧
  (∀ u v, u ∉ caseTwoR0Star G p q vᵢ → v ∉ caseTwoR0Star G p q vᵢ →
    (G'.Adj u v ↔ (caseTwoUpwardGraph G p q vᵢ).Adj u v)) ∧
  (∀ x ∈ caseTwoR0Star G p q vᵢ, ∀ y ∈ caseTwoRNStar G p q vᵢ,
    G'.Adj x y → (caseTwoUpwardGraph G p q vᵢ).Adj x y) ∧
  (∀ x ∈ caseTwoR0Star G p q vᵢ, ∀ z ∈ caseTwoR0Star G p q vᵢ,
    ¬ G'.Adj x z → ¬ (caseTwoUpwardGraph G p q vᵢ).Adj x z) ∧
  (∀ x ∈ caseTwoRi0 G p q vᵢ, ∀ y ∈ caseTwoRNStar G p q vᵢ, ¬ G'.Adj x y) ∧
  (∀ u ∈ caseTwoRi0 G p q vᵢ, ∀ w ∈ caseTwoRi0 G p q vᵢ,
    ¬ (caseTwoUpwardGraph G p q vᵢ).Adj u w → ¬ G'.Adj u w) ∧
  (∑ v : Fin n, (G'.neighborSet v).ncard =
    ∑ v : Fin n, ((caseTwoUpwardGraph G p q vᵢ).neighborSet v).ncard) ∧
  (∀ v ∈ jmsR G p q, c₂ ≤ (G'.neighborSet v).ncard ∧ (G'.neighborSet v).ncard ≤ c₁)

/-- Definitional equation for `CaseTwoInv`. -/
theorem caseTwoInv_def {n : ℕ} (c₁ c₂ : ℕ) (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n)
    (G' : SimpleGraph (Fin n)) :
    CaseTwoInv c₁ c₂ G p q vᵢ G' =
      ((∀ u v, u ∉ jmsR G p q ∨ v ∉ jmsR G p q →
        (G'.Adj u v ↔ (caseTwoUpwardGraph G p q vᵢ).Adj u v)) ∧
      (∀ u v, u ∉ caseTwoR0Star G p q vᵢ → v ∉ caseTwoR0Star G p q vᵢ →
        (G'.Adj u v ↔ (caseTwoUpwardGraph G p q vᵢ).Adj u v)) ∧
      (∀ x ∈ caseTwoR0Star G p q vᵢ, ∀ y ∈ caseTwoRNStar G p q vᵢ,
        G'.Adj x y → (caseTwoUpwardGraph G p q vᵢ).Adj x y) ∧
      (∀ x ∈ caseTwoR0Star G p q vᵢ, ∀ z ∈ caseTwoR0Star G p q vᵢ,
        ¬ G'.Adj x z → ¬ (caseTwoUpwardGraph G p q vᵢ).Adj x z) ∧
      (∀ x ∈ caseTwoRi0 G p q vᵢ, ∀ y ∈ caseTwoRNStar G p q vᵢ, ¬ G'.Adj x y) ∧
      (∀ u ∈ caseTwoRi0 G p q vᵢ, ∀ w ∈ caseTwoRi0 G p q vᵢ,
        ¬ (caseTwoUpwardGraph G p q vᵢ).Adj u w → ¬ G'.Adj u w) ∧
      (∑ v : Fin n, (G'.neighborSet v).ncard =
        ∑ v : Fin n, ((caseTwoUpwardGraph G p q vᵢ).neighborSet v).ncard) ∧
      (∀ v ∈ jmsR G p q, c₂ ≤ (G'.neighborSet v).ncard ∧ (G'.neighborSet v).ncard ≤ c₁)) := by
  rfl

/-- Characterization of `CaseTwoInv`. -/
@[simp, grind =]
theorem caseTwoInv_iff {n : ℕ} (c₁ c₂ : ℕ) (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n)
    (G' : SimpleGraph (Fin n)) :
    CaseTwoInv c₁ c₂ G p q vᵢ G' ↔
      (∀ u v, u ∉ jmsR G p q ∨ v ∉ jmsR G p q →
        (G'.Adj u v ↔ (caseTwoUpwardGraph G p q vᵢ).Adj u v)) ∧
      (∀ u v, u ∉ caseTwoR0Star G p q vᵢ → v ∉ caseTwoR0Star G p q vᵢ →
        (G'.Adj u v ↔ (caseTwoUpwardGraph G p q vᵢ).Adj u v)) ∧
      (∀ x ∈ caseTwoR0Star G p q vᵢ, ∀ y ∈ caseTwoRNStar G p q vᵢ,
        G'.Adj x y → (caseTwoUpwardGraph G p q vᵢ).Adj x y) ∧
      (∀ x ∈ caseTwoR0Star G p q vᵢ, ∀ z ∈ caseTwoR0Star G p q vᵢ,
        ¬ G'.Adj x z → ¬ (caseTwoUpwardGraph G p q vᵢ).Adj x z) ∧
      (∀ x ∈ caseTwoRi0 G p q vᵢ, ∀ y ∈ caseTwoRNStar G p q vᵢ, ¬ G'.Adj x y) ∧
      (∀ u ∈ caseTwoRi0 G p q vᵢ, ∀ w ∈ caseTwoRi0 G p q vᵢ,
        ¬ (caseTwoUpwardGraph G p q vᵢ).Adj u w → ¬ G'.Adj u w) ∧
      (∑ v : Fin n, (G'.neighborSet v).ncard =
        ∑ v : Fin n, ((caseTwoUpwardGraph G p q vᵢ).neighborSet v).ncard) ∧
      (∀ v ∈ jmsR G p q, c₂ ≤ (G'.neighborSet v).ncard ∧ (G'.neighborSet v).ncard ≤ c₁) := by
  rfl

/-- Outside `jmsR G p q`, `G'` has the same neighbor sets as `caseTwoUpwardGraph G p q vᵢ`. -/
theorem CaseTwoInv.neighborSet_of_notMem_jmsR {n c₁ c₂ : ℕ} {G G' : SimpleGraph (Fin n)}
    {p q vᵢ w : Fin n} (hinv : CaseTwoInv c₁ c₂ G p q vᵢ G') (hw : w ∉ jmsR G p q) :
    G'.neighborSet w = (caseTwoUpwardGraph G p q vᵢ).neighborSet w := by
  ext u; exact hinv.1 w u (Or.inl hw)

/-- Any downward-twist pivot `(x, y)` in `caseTwoR0Star × caseTwoRNStar` satisfies
`x ∈ refinedR0 G p q`. -/
theorem CaseTwoInv.mem_refinedR0_of_adj {n c₁ c₂ : ℕ} {G G' : SimpleGraph (Fin n)}
    {p q vᵢ x y : Fin n} (hinv : CaseTwoInv c₁ c₂ G p q vᵢ G')
    (hx : x ∈ caseTwoR0Star G p q vᵢ) (hy : y ∈ caseTwoRNStar G p q vᵢ) (hxy : G'.Adj x y) :
    x ∈ refinedR0 G p q := by
  rcases mem_caseTwoR0Star_iff.mp hx with hx0 | hxi0
  · exact hx0
  · exact False.elim (hinv.2.2.2.2.1 x hxi0 y hy hxy)

/-- The Step 1 upward-twist graph `caseTwoUpwardGraph G p q vᵢ` satisfies `CaseTwoInv`. -/
theorem caseTwoInv_upwardGraph {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q vᵢ : Fin n} {G : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) (hvᵢK : vᵢ ∈ jmsK G p)
    (hRi_adj : ∃ a ∈ refinedRi G p q vᵢ, ∃ b ∈ refinedRi G p q vᵢ, G.Adj a b) :
    CaseTwoInv c₁ c₂ G p q vᵢ (caseTwoUpwardGraph G p q vᵢ) := by
  have hSR := (jms_disjoint_jmsR_and_union_eq_univ G p q).1
  have hdep := caseTwoUpwardGraph_depressSeq_mem_simpleRegion hD hG hnb hno11 hvᵢK hRi_adj
  refine ⟨fun _ _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ h ↦ h,
    fun _ _ _ _ h ↦ h, fun x hx y hy ↦
      caseTwoUpwardGraph_not_adj_caseTwoRi0_caseTwoRNStar hnb hno11 hvᵢK hx hy,
    fun _ _ _ _ h ↦ h, rfl, fun v hvR ↦ ?_⟩
  have hvp : v ≠ p := ne_of_disj hSR.symm hvR (mem_jmsS_iff.mpr (Or.inl rfl))
  have hvq : v ≠ q := ne_of_disj hSR.symm hvR (mem_jmsS_iff.mpr (Or.inr rfl))
  have hvb := (mem_simpleRegion_iff.mp hdep).2.1 v
  simpa [depressSeq_apply, hvp, hvq] using hvb

private lemma sum_ncard_hingeFlip {n : ℕ} (G' : SimpleGraph (Fin n)) {x y z : Fin n}
    (hyz : y ≠ z) (hxz : x ≠ z) (hxy : G'.Adj x y) (hnxz : ¬ G'.Adj x z) :
    ∑ v : Fin n, ((hingeFlip G' x y z).neighborSet v).ncard =
      ∑ v : Fin n, (G'.neighborSet v).ncard := by
  classical
  let f : Fin n → ℕ := fun v ↦ (G'.neighborSet v).ncard
  let g : Fin n → ℕ := fun v ↦ ((hingeFlip G' x y z).neighborSet v).ncard
  obtain ⟨hy, hz, hrest⟩ := hingeFlip_ncard_neighborSet G' hyz hxz hxy hnxz
  have hpos : 0 < f y := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hxy.symm⟩
  have hz_mem : z ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_univ z⟩
  have hrest_eq : ∑ v ∈ (Finset.univ.erase y).erase z, g v =
      ∑ v ∈ (Finset.univ.erase y).erase z, f v := Finset.sum_congr rfl fun v hv ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at hv; exact hrest v hv.2.1 hv.1
  change ∑ v : Fin n, g v = ∑ v : Fin n, f v
  rw [← Finset.add_sum_erase _ g (Finset.mem_univ y), ← Finset.add_sum_erase _ g hz_mem,
    ← Finset.add_sum_erase _ f (Finset.mem_univ y), ← Finset.add_sum_erase _ f hz_mem, hrest_eq]
  have hy' : g y = f y - 1 := hy
  have hz' : g z = f z + 1 := hz
  omega

private lemma ncard_ge_c2_of_adj_outside_jmsR {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q vᵢ : Fin n} {G G' : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hout : ∀ u v, u ∉ jmsR G p q ∨ v ∉ jmsR G p q →
      (G'.Adj u v ↔ (caseTwoUpwardGraph G p q vᵢ).Adj u v))
    {v : Fin n} (hvR : v ∈ jmsR G p q) :
    1 ≤ (G'.neighborSet v).ncard ∧ c₂ ≤ (G'.neighborSet v).ncard := by
  have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
  have hsub : (↑(jmsX G p ∩ jmsX G v) : Set (Fin n)) ⊆ G'.neighborSet v := fun w hw ↦ by
    rw [Finset.mem_coe, Finset.mem_inter] at hw
    have hwK : w ∈ jmsK G p := mem_jmsK_iff.mpr (Or.inl hw.1)
    have hw_notR : w ∉ jmsR G p q := Finset.disjoint_left.mp hKR hwK
    have hvw_G : G.Adj v w := mem_jmsX_iff.mp hw.2
    have hvw_star : (caseTwoUpwardGraph G p q vᵢ).Adj v w := by
      rw [caseTwoUpwardGraph_adj]
      refine ⟨hvw_G.ne, Or.inl ⟨hvw_G, fun y hy heq ↦ ?_⟩⟩
      have hyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ hy)
      have hpyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoParent_mem_refinedRi hy)
      exact sym2_ne_of_mem_disj hKR hwK hyR hpyR (Sym2.eq_swap ▸ heq)
    exact (hout v w (Or.inr hw_notR)).mpr hvw_star
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hle
  have hinter := Finset.card_inter_add_card_sdiff (jmsX G p) (jmsX G v)
  have hsdiff := card_sdiff_jmsX_le_one_of_mem_jmsR hvR
  obtain ⟨hc2, h2⟩ := card_jmsX_ge hD hG
  omega

private lemma preWitnessTrail_caseTwo_six {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q vᵢs y x z d vⱼ : Fin n} (hKR : Disjoint (jmsK G p) (jmsR G p q))
    (hviK : vᵢs ∈ jmsK G p) (hvjK : vⱼ ∈ jmsK G p) (hvivj : vᵢs ≠ vⱼ)
    (hyR : y ∈ jmsR G p q) (hxR : x ∈ jmsR G p q) (hzR : z ∈ jmsR G p q) (hdR : d ∈ jmsR G p q)
    (hdisj_xy_z : y ≠ z ∨ x ≠ d) (hxz : x ≠ z) (hnot_viy : ¬ G.Adj vᵢs y)
    (hG_xy : G.Adj x y) (hn_xz : ¬ G.Adj x z) (hG_zd : G.Adj z d) (hn_vjd : ¬ G.Adj vⱼ d) :
    IsPreWitnessTrail G vᵢs vⱼ [vᵢs, y, x, z, d, vⱼ] := by
  rw [isPreWitnessTrail_iff]
  refine ⟨?_, rfl, rfl, ⟨2, rfl⟩, by simp⟩
  rw [isAltTrail_iff]
  refine ⟨by simp, fun k pr hk ↦ ?_, ?_⟩
  · rcases k with _ | _ | _ | _ | _ | k
    · obtain rfl : (vᵢs, y) = pr := Option.some.inj hk
      exact ⟨ne_of_disj hKR hviK hyR, by simp [hnot_viy]⟩
    · obtain rfl : (y, x) = pr := Option.some.inj hk
      exact ⟨hG_xy.ne.symm, by simp [hG_xy.symm]⟩
    · obtain rfl : (x, z) = pr := Option.some.inj hk
      exact ⟨hxz, by simp [hn_xz]⟩
    · obtain rfl : (z, d) = pr := Option.some.inj hk
      exact ⟨hG_zd.ne, by simp [hG_zd]⟩
    · obtain rfl : (d, vⱼ) = pr := Option.some.inj hk
      exact ⟨ne_of_disj hKR.symm hdR hvjK, by simp [show ¬ G.Adj d vⱼ from fun h ↦ hn_vjd h.symm]⟩
    · simp at hk
  · have he04 : s(vᵢs, y) ≠ s(d, vⱼ) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ne_of_disj hKR hviK hdR h1
      · exact hvivj h1
    have he13 : s(y, x) ≠ s(z, d) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hdisj_xy_z.elim (· h1) (· h2)
      · exact hxz h2
    have he24 : s(x, z) ≠ s(d, vⱼ) := fun h ↦
      (sym2_ne_of_mem_disj hKR hvjK hxR hzR) (Sym2.eq_swap ▸ h.symm)
    simp [(sym2_ne_of_adj_of_not_adj hG_xy.symm hnot_viy).symm,
      sym2_ne_of_mem_disj hKR hviK hxR hzR,
      (sym2_ne_of_adj_of_not_adj hG_zd hnot_viy).symm, he04,
      sym2_ne_of_adj_of_not_adj hG_xy.symm hn_xz, he13,
      sym2_ne_of_adj_of_not_adj hG_xy.symm (fun h ↦ hn_vjd h.symm),
      (sym2_ne_of_adj_of_not_adj hG_zd hn_xz).symm, he24,
      sym2_ne_of_adj_of_not_adj hG_zd (fun h ↦ hn_vjd h.symm)]

/-- In any graph `G'` satisfying `CaseTwoInv`, every vertex of `caseTwoR0Star G p q vᵢ` is
adjacent to every vertex of `jmsK G p`. -/
theorem CaseTwoInv.adj_jmsK_of_mem_caseTwoR0Star {n c₁ c₂ : ℕ} {G G' : SimpleGraph (Fin n)}
    {p q vᵢ w k : Fin n} (hinv : CaseTwoInv c₁ c₂ G p q vᵢ G')
    (hw : w ∈ caseTwoR0Star G p q vᵢ) (hk : k ∈ jmsK G p) : G'.Adj w k := by
  have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
  have hk_notR : k ∉ jmsR G p q := Finset.disjoint_left.mp hKR hk
  exact (hinv.1 w k (Or.inr hk_notR)).mpr (caseTwoUpwardGraph_adj_jmsK_of_mem_caseTwoR0Star hw hk)

/-- In any graph `G'` satisfying `CaseTwoInv`, `caseTwoRNStar G p q vᵢ` is an independent set. -/
theorem CaseTwoInv.isIndepSet_caseTwoRNStar {n c₁ c₂ : ℕ} {G G' : SimpleGraph (Fin n)}
    {p q vᵢ : Fin n} (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) (hvᵢK : vᵢ ∈ jmsK G p)
    (hinv : CaseTwoInv c₁ c₂ G p q vᵢ G') :
    G'.IsIndepSet (caseTwoRNStar G p q vᵢ : Set (Fin n)) := by
  have hdisj := disjoint_caseTwoR0Star_caseTwoRNStar G p q vᵢ
  intro a ha b hb hne hadj
  rw [Finset.mem_coe] at ha hb
  have ha_not0 : a ∉ caseTwoR0Star G p q vᵢ := Finset.disjoint_right.mp hdisj ha
  have hb_not0 : b ∉ caseTwoR0Star G p q vᵢ := Finset.disjoint_right.mp hdisj hb
  have hstar := (hinv.2.1 a b ha_not0 hb_not0).mp hadj
  exact caseTwoUpwardGraph_isIndepSet_caseTwoRNStar hnb hno11 hvᵢK ha hb hne hstar

/-- In any graph `G'` satisfying `CaseTwoInv`, there are no edges between `caseTwoRi0 G p q vᵢ`
and `caseTwoRNStar G p q vᵢ`. -/
theorem CaseTwoInv.not_adj_caseTwoRi0_caseTwoRNStar {n c₁ c₂ : ℕ} {G G' : SimpleGraph (Fin n)}
    {p q vᵢ x y : Fin n} (hinv : CaseTwoInv c₁ c₂ G p q vᵢ G')
    (hx : x ∈ caseTwoRi0 G p q vᵢ) (hy : y ∈ caseTwoRNStar G p q vᵢ) : ¬ G'.Adj x y :=
  hinv.2.2.2.2.1 x hx y hy

private lemma caseTwoInv_hingeFlip_R0Star_upper {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q vᵢ : Fin n} {G G' : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs) (hvᵢK : vᵢ ∈ jmsK G p)
    (hRi_adj : ∃ a ∈ refinedRi G p q vᵢ, ∃ b ∈ refinedRi G p q vᵢ, G.Adj a b)
    (hinv : CaseTwoInv c₁ c₂ G p q vᵢ G') {x z y : Fin n}
    (hx : x ∈ caseTwoR0Star G p q vᵢ) (hz : z ∈ caseTwoR0Star G p q vᵢ)
    (hy : y ∈ caseTwoRNStar G p q vᵢ) (hxz : x ≠ z) (hxy : G'.Adj x y) (hnxz : ¬ G'.Adj x z) :
    ((hingeFlip G' x y z).neighborSet z).ncard ≤ c₁ := by
  classical
  by_contra hgt
  have hc₁_lt : c₁ < ((hingeFlip G' x y z).neighborSet z).ncard := by omega
  have hno7 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 7 p q vs :=
    fun ⟨vs, hvs⟩ ↦ hno11 ⟨vs, hvs.mono (by decide)⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hKR, huniv, _, _, hK_clique, _, _⟩ :=
    jms_initial_structure hnb hno7
  have ⟨hSX, _⟩ := disjoint_jmsS_jmsX_and_jmsY hnb
  have hRpart := caseTwoR0Star_union_caseTwoRNStar hnb hno11 hvᵢK hRi_adj
  have hx0 : x ∈ refinedR0 G p q := hinv.mem_refinedR0_of_adj hx hy hxy
  have hx_notRi : x ∉ refinedRi G p q vᵢ :=
    Finset.disjoint_left.mp (disjoint_refinedR0_refinedRi G p q vᵢ) hx0
  have hx_nev : x ≠ vᵢ := ne_of_disj hKR.symm (refinedR0_subset_jmsR G p q hx0) hvᵢK
  have hnb_x := caseTwoUpwardGraph_neighborSet_of_notMem (G := G) (p := p) (q := q)
    hx_notRi hx_nev
  have hG_xy : G.Adj x y := by
    rw [← mem_neighborSet, ← hnb_x]; exact hinv.2.2.1 x hx y hy hxy
  have hn_xz : ¬ G.Adj x z := by
    rw [← mem_neighborSet, ← hnb_x]; exact hinv.2.2.2.1 x hx z hz hnxz
  have hX_two := (card_jmsX_ge hD hG).2
  have hvⱼ_pos : 0 < ((jmsX G p).erase vᵢ).card := by
    by_cases hvix : vᵢ ∈ jmsX G p <;>
      [rw [Finset.card_erase_of_mem hvix]; rw [Finset.erase_eq_of_notMem hvix]] <;> omega
  obtain ⟨vⱼ, hvⱼ_er⟩ := Finset.card_pos.mp hvⱼ_pos
  obtain ⟨hvⱼ_ne, hvⱼX⟩ := Finset.mem_erase.mp hvⱼ_er
  have hvⱼK : vⱼ ∈ jmsK G p := mem_jmsK_iff.mpr (Or.inl hvⱼX)
  have hvⱼS : vⱼ ∉ jmsS p q := Finset.disjoint_right.mp hSX hvⱼX
  have hdeg_vj : (G.neighborSet vⱼ).ncard ≤ c₁ := by
    rw [mem_realizations_iff.mp hG vⱼ, perturbSeq_apply_of_ne D
      (fun h ↦ hvⱼS (mem_jmsS_iff.mpr (Or.inl h)))
      (fun h ↦ hvⱼS (mem_jmsS_iff.mpr (Or.inr h)))]
    exact ((mem_simpleRegion_iff.mp hD).2.1 vⱼ).2
  have hG_adj_vj : ∀ r ∈ caseTwoR0Star G p q vᵢ, G.Adj r vⱼ := fun r hr ↦ by
    rcases mem_caseTwoR0Star_iff.mp hr with hr0 | hri0
    · exact mem_jmsX_iff.mp ((mem_refinedR0_iff.mp hr0).2 hvⱼK)
    · exact adj_of_mem_refinedRi_of_ne (caseTwoRi0_subset_refinedRi G p q vᵢ hri0) hvⱼK hvⱼ_ne
  set R₀s := caseTwoR0Star G p q vᵢ
  set G_star := caseTwoUpwardGraph G p q vᵢ
  set G'' := hingeFlip G' x y z
  let N''z : Finset (Fin n) := Finset.univ.filter (G''.Adj z ·)
  let Nz : Finset (Fin n) := Finset.univ.filter (G.Adj z ·)
  let Nv : Finset (Fin n) := Finset.univ.filter (G.Adj vⱼ ·)
  have hN''z_card : N''z.card = (G''.neighborSet z).ncard := by
    rw [← Set.ncard_coe_finset, show (N''z : Set _) = G''.neighborSet z by ext; simp [N''z]]
  have hNv_card : Nv.card = (G.neighborSet vⱼ).ncard := by
    rw [← Set.ncard_coe_finset, show (Nv : Set _) = G.neighborSet vⱼ by ext; simp [Nv]]
  have hstar_of_off : ∀ w ∉ R₀s, w ∈ N''z → G_star.Adj z w := fun w hw_not0 hw_mem ↦ by
    have hzw'' : G''.Adj z w := (Finset.mem_filter.mp hw_mem).2
    have hne_xz : s(z, w) ≠ s(x, z) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨hzx, _⟩ | ⟨_, hwx⟩
      · exact hxz hzx.symm
      · exact hw_not0 (hwx ▸ hx)
    have hzw' : G'.Adj z w := by
      rcases (hingeFlip_adj_of_ne G' hxz z w).mp hzw'' with ⟨h', _⟩ | heq
      · exact h'
      · exact False.elim (hne_xz heq)
    by_cases hwN : w ∈ caseTwoRNStar G p q vᵢ
    · exact hinv.2.2.1 z hz w hwN hzw'
    · have hw_notR : w ∉ jmsR G p q := by
        rw [← hRpart, Finset.mem_union]; exact fun h ↦ h.elim hw_not0 hwN
      exact (hinv.1 z w (Or.inr hw_notR)).mp hzw'
  have hsub_in_er : N''z ∩ R₀s ⊆ R₀s.erase z := fun w hw ↦ by
    rw [Finset.mem_inter, Finset.mem_filter] at hw
    exact Finset.mem_erase.mpr ⟨(G''.ne_of_adj hw.1.2).symm, hw.2⟩
  have hcard_in_base : (N''z ∩ R₀s).card ≤ R₀s.card - 1 := by
    have hle := Finset.card_le_card hsub_in_er; rwa [Finset.card_erase_of_mem hz] at hle
  have hR₀s_pos : 1 ≤ R₀s.card := Finset.card_pos.mpr ⟨z, hz⟩
  have hN''z_bound : N''z.card ≤ (R₀s.card - 1) + (Nz \ R₀s).card := by
    have hsplit := Finset.card_inter_add_card_sdiff N''z R₀s
    rcases mem_caseTwoR0Star_iff.mp hz with hz0 | hzi0
    · have hz_notRi : z ∉ refinedRi G p q vᵢ :=
        Finset.disjoint_left.mp (disjoint_refinedR0_refinedRi G p q vᵢ) hz0
      have hnb_z := caseTwoUpwardGraph_neighborSet_of_notMem (G := G) (p := p) (q := q)
        hz_notRi (ne_of_disj hKR.symm (refinedR0_subset_jmsR G p q hz0) hvᵢK)
      have hsub_off : N''z \ R₀s ⊆ Nz \ R₀s := fun w hw ↦ by
        rw [Finset.mem_sdiff] at hw
        have hzw_star : w ∈ G_star.neighborSet z := hstar_of_off w hw.2 hw.1
        rw [hnb_z, mem_neighborSet] at hzw_star
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hzw_star⟩, hw.2⟩
      have hcard_off := Finset.card_le_card hsub_off
      omega
    · set pz := caseTwoParent G p q vᵢ z
      have hpz_Ri : pz ∈ refinedRi G p q vᵢ := caseTwoParent_mem_refinedRi hzi0
      have hzpz_G : G.Adj z pz := caseTwoParent_adj hzi0
      have hpz_nez : pz ≠ z := (caseTwoParent_ne hzi0).symm
      have hoff_alt : ∀ w ∈ N''z \ R₀s, (G.Adj z w ∧ w ≠ pz) ∨ w = vᵢ := fun w hw ↦ by
        have hw' := Finset.mem_sdiff.mp hw
        have hzw_star := hstar_of_off w hw'.2 hw'.1
        rw [caseTwoUpwardGraph_adj] at hzw_star
        rcases hzw_star.2 with ⟨hG_zw, hnot_del⟩ | ⟨_, _, heq⟩
        · exact Or.inl ⟨hG_zw, fun hweq ↦ hnot_del z hzi0 (by rw [hweq])⟩
        · have hzR := refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ hzi0)
          rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hzv, _⟩
          · exact Or.inr rfl
          · exact False.elim (Finset.disjoint_left.mp hKR hvᵢK (hzv ▸ hzR))
      by_cases hpz1 : pz ∈ caseTwoRi1 G p q vᵢ
      · have hpz_not0 : pz ∉ R₀s := fun h ↦ (mem_caseTwoR0Star_iff.mp h).elim
          (Finset.disjoint_left.mp (disjoint_refinedR0_refinedRi G p q vᵢ) · hpz_Ri)
          (Finset.disjoint_left.mp (disjoint_caseTwoRi1_caseTwoRi0 G p q vᵢ) hpz1 ·)
        have hpz_mem_off : pz ∈ Nz \ R₀s :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ pz, hzpz_G⟩, hpz_not0⟩
        have hv_not_mem : vᵢ ∉ (Nz \ R₀s).erase pz := fun hv_er ↦
          not_adj_of_mem_refinedRi (caseTwoRi0_subset_refinedRi G p q vᵢ hzi0)
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv_er).2).1).2
        have hsub_off : N''z \ R₀s ⊆ insert vᵢ ((Nz \ R₀s).erase pz) := fun w hw ↦ by
          rcases hoff_alt w hw with ⟨hG_zw, hwpz⟩ | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwpz, Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hG_zw⟩, (Finset.mem_sdiff.mp hw).2⟩⟩)
          · exact Finset.mem_insert_self _ _
        have hcard_off := (Finset.card_le_card hsub_off).trans
          (Finset.card_insert_of_notMem hv_not_mem).le
        have hpos_off : 0 < (Nz \ R₀s).card := Finset.card_pos.mpr ⟨pz, hpz_mem_off⟩
        rw [Finset.card_erase_of_mem hpz_mem_off] at hcard_off
        omega
      · have hpz0 : pz ∈ caseTwoRi0 G p q vᵢ := by
          rw [← caseTwoRi1_union_caseTwoRi0 G p q vᵢ, Finset.mem_union] at hpz_Ri
          exact hpz_Ri.resolve_left hpz1
        have hpz_R0s : pz ∈ R₀s := mem_caseTwoR0Star_iff.mpr (Or.inr hpz0)
        have hn_zpz'' : ¬ G''.Adj z pz := fun hadj ↦ by
          have hne_xz : s(z, pz) ≠ s(x, z) := fun hs ↦ by
            rcases Sym2.eq_iff.mp hs with ⟨hzx, _⟩ | ⟨_, hpzx⟩
            · exact hxz hzx.symm
            · exact Finset.disjoint_left.mp (disjoint_refinedR0_refinedRi G p q vᵢ) hx0
                (hpzx ▸ hpz_Ri)
          rcases (hingeFlip_adj_of_ne G' hxz z pz).mp hadj with ⟨h', _⟩ | heq
          · exact hinv.2.2.2.2.2.1 z hzi0 pz hpz0 (caseTwoUpwardGraph_not_adj_parent hvᵢK hzi0) h'
          · exact hne_xz heq
        have hsub_in : N''z ∩ R₀s ⊆ (R₀s.erase z).erase pz := fun w hw ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hn_zpz''
            (h ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2), hsub_in_er hw⟩
        have hpz_er : pz ∈ R₀s.erase z := Finset.mem_erase.mpr ⟨hpz_nez, hpz_R0s⟩
        have hcard_in : (N''z ∩ R₀s).card ≤ R₀s.card - 2 := by
          have hle := Finset.card_le_card hsub_in
          rwa [Finset.card_erase_of_mem hpz_er, Finset.card_erase_of_mem hz] at hle
        have htwo_R0s : 2 ≤ R₀s.card := by
          have h1 := Finset.card_erase_add_one hpz_er; rw [Finset.card_erase_of_mem hz] at h1; omega
        have hsub_off : N''z \ R₀s ⊆ insert vᵢ (Nz \ R₀s) := fun w hw ↦ by
          rcases hoff_alt w hw with ⟨hG_zw, _⟩ | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hG_zw⟩, (Finset.mem_sdiff.mp hw).2⟩)
          · exact Finset.mem_insert_self _ _
        have hcard_off : (N''z \ R₀s).card ≤ (Nz \ R₀s).card + 1 :=
          (Finset.card_le_card hsub_off).trans (Finset.card_insert_le _ _)
        omega
  have hR₀s_le_Nv : R₀s.card ≤ (Nv ∩ R₀s).card := Finset.card_le_card fun r hr ↦
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ r, (hG_adj_vj r hr).symm⟩, hr⟩
  have hvⱼ_mem_off : vⱼ ∈ Nz \ R₀s := Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ vⱼ, hG_adj_vj z hz⟩,
      fun h0 ↦ Finset.disjoint_left.mp hKR hvⱼK (caseTwoR0Star_subset_jmsR G p q vᵢ h0)⟩
  have hsplit_Nv := Finset.card_inter_add_card_sdiff Nv R₀s
  rw [hNv_card] at hsplit_Nv
  have herase_vj := Finset.card_erase_add_one hvⱼ_mem_off
  have hlt_diff : (Nv \ R₀s).card < ((Nz \ R₀s).erase vⱼ).card := by
    rw [← hN''z_card] at hc₁_lt; omega
  obtain ⟨d, hd_erase, hd_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_diff
  rw [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_filter] at hd_erase
  have hdvⱼ : d ≠ vⱼ := hd_erase.1
  have hG_zd : G.Adj z d := hd_erase.2.1.2
  have hd_not0s : d ∉ R₀s := hd_erase.2.2
  have hn_vjd : ¬ G.Adj vⱼ d := fun h ↦
    hd_not (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ d, h⟩, hd_not0s⟩)
  have hzR : z ∈ jmsR G p q := caseTwoR0Star_subset_jmsR G p q vᵢ hz
  have hd_inf : d ∈ refinedRInf G p q := by
    have huniv_d : d ∈ jmsS p q ∪ jmsK G p ∪ jmsY G p ∪ jmsR G p q := huniv ▸ Finset.mem_univ d
    simp only [Finset.mem_union] at huniv_d
    rcases huniv_d with ((hdS | hdK) | hdY) | hdR
    · have hzX : z ∈ jmsX G p := mem_jmsX_of_adj_or_adj hnb ((mem_jmsS_iff.mp hdS).elim
        (fun hp ↦ Or.inl (hp ▸ hG_zd.symm)) (fun hq ↦ Or.inr (hq ▸ hG_zd.symm)))
      exact False.elim (Finset.disjoint_right.mp (jms_disjoint_jmsR_and_union_eq_univ G p q).2.1
        hzR hzX)
    · exact False.elim (hn_vjd (hK_clique hvⱼK hdK hdvⱼ.symm))
    · exact False.elim (jms_not_adj_of_mem_jmsY_of_mem_jmsR hdY hzR hG_zd.symm)
    · rw [caseTwo_jmsR_eq_of_adj_refinedRi hnb hno11 hvᵢK hRi_adj, Finset.mem_union,
        Finset.mem_union] at hdR
      rcases hdR with (hd0 | hdRi) | hdInf
      · exact False.elim (hd_not0s (mem_caseTwoR0Star_iff.mpr (Or.inl hd0)))
      · exact False.elim (hn_vjd (adj_of_mem_refinedRi_of_ne hdRi hvⱼK hvⱼ_ne).symm)
      · exact hdInf
  have hdR : d ∈ jmsR G p q := refinedRInf_subset_jmsR G p q hd_inf
  have hex_vis : ∃ vᵢs ∈ jmsK G p, vᵢs ≠ vⱼ ∧ ¬ G.Adj vᵢs y := by
    rcases mem_caseTwoRNStar_iff.mp hy with hyInf | hy1
    · have hc2 : 2 ≤ (jmsK G p \ jmsX G y).card := (mem_refinedRInf_iff.mp hyInf).2
      have hpos : 0 < ((jmsK G p \ jmsX G y).erase vⱼ).card := by
        by_cases hvjy : vⱼ ∈ jmsK G p \ jmsX G y <;>
          [rw [Finset.card_erase_of_mem hvjy]; rw [Finset.erase_eq_of_notMem hvjy]] <;> omega
      obtain ⟨vᵢs, hvᵢs_er⟩ := Finset.card_pos.mp hpos
      obtain ⟨hne, hvᵢs_sd⟩ := Finset.mem_erase.mp hvᵢs_er
      obtain ⟨hvᵢsK, hvᵢs_n⟩ := Finset.mem_sdiff.mp hvᵢs_sd
      exact ⟨vᵢs, hvᵢsK, hne, fun h ↦ hvᵢs_n (mem_jmsX_iff.mpr h.symm)⟩
    · exact ⟨vᵢ, hvᵢK, hvⱼ_ne.symm, fun h ↦
        not_adj_of_mem_refinedRi (caseTwoRi1_subset_refinedRi G p q vᵢ hy1) h.symm⟩
  obtain ⟨vᵢs, hvᵢsK, hvivj, hn_viy⟩ := hex_vis
  have hxR : x ∈ jmsR G p q := refinedR0_subset_jmsR G p q hx0
  have hyR : y ∈ jmsR G p q := caseTwoRNStar_subset_jmsR G p q vᵢ hy
  have htr := preWitnessTrail_caseTwo_six hKR hvᵢsK hvⱼK hvivj hyR hxR hzR hdR
    (Or.inl (ne_of_disj (disjoint_caseTwoR0Star_caseTwoRNStar G p q vᵢ).symm hy hz)) hxz
    hn_viy hG_xy hn_xz hG_zd hn_vjd
  refine no_preWitnessTrail_between_jmsK hnb hno11 hvᵢsK hvⱼK hvivj htr fun w hw ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hvᵢsK, hvⱼK, hyR, hxR, hzR, hdR]

/-- A single Step 2 downward-twist step preserves `CaseTwoInv`. -/
theorem caseTwoInv_hingeFlip {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q vᵢ : Fin n} {G G' G'' : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs) (hvᵢK : vᵢ ∈ jmsK G p)
    (hRi_adj : ∃ a ∈ refinedRi G p q vᵢ, ∃ b ∈ refinedRi G p q vᵢ, G.Adj a b)
    (hinv : CaseTwoInv c₁ c₂ G p q vᵢ G')
    (hstep : IsCaseTwoDownwardTwistStep G p q vᵢ G' G'') :
    CaseTwoInv c₁ c₂ G p q vᵢ G'' := by
  obtain ⟨x, hx, z, hz, y, hy, hxz, hxy, hnxz, rfl⟩ := hstep
  have h0N := disjoint_caseTwoR0Star_caseTwoRNStar G p q vᵢ
  have hyz : y ≠ z := ne_of_disj h0N.symm hy hz
  have hx0 : x ∈ refinedR0 G p q := hinv.mem_refinedR0_of_adj hx hy hxy
  have hxR : x ∈ jmsR G p q := caseTwoR0Star_subset_jmsR G p q vᵢ hx
  have hzR : z ∈ jmsR G p q := caseTwoR0Star_subset_jmsR G p q vᵢ hz
  have hyR : y ∈ jmsR G p q := caseTwoRNStar_subset_jmsR G p q vᵢ hy
  have hout_R : ∀ u v, u ∉ jmsR G p q ∨ v ∉ jmsR G p q →
      ((hingeFlip G' x y z).Adj u v ↔ (caseTwoUpwardGraph G p q vᵢ).Adj u v) := fun u v huv ↦ by
    rw [hingeFlip_adj_of_ne G' hxz]
    have hne : ∀ {w}, w ∈ jmsR G p q → s(u, v) ≠ s(x, w) := fun _ hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huv with h | h <;>
        contradiction
    simpa [hne hyR, hne hzR] using hinv.1 u v huv
  have hout_R0s : ∀ u v, u ∉ caseTwoR0Star G p q vᵢ → v ∉ caseTwoR0Star G p q vᵢ →
      ((hingeFlip G' x y z).Adj u v ↔ (caseTwoUpwardGraph G p q vᵢ).Adj u v) := fun u v hu hv ↦ by
    rw [hingeFlip_adj_of_ne G' hxz]
    have hne : ∀ {w}, s(u, v) ≠ s(x, w) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact absurd hx (by assumption)
    simpa [hne, hne] using hinv.2.1 u v hu hv
  have hne_RN : ∀ {a b}, a ∈ caseTwoR0Star G p q vᵢ → b ∈ caseTwoRNStar G p q vᵢ →
      s(a, b) ≠ s(x, z) := fun _ hb hs ↦ by
    rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨_, h⟩
    · exact ne_of_disj h0N hz hb h.symm
    · exact ne_of_disj h0N hx hb h.symm
  refine ⟨hout_R, hout_R0s, fun x' hx' y' hy' h' ↦ ?_, fun x' hx' z' hz' hn' ↦ ?_,
    fun x' hx' y' hy' h' ↦ ?_, fun u hu w hw hnot h' ↦ ?_, ?_, fun v hvR ↦ ?_⟩
  · rcases (hingeFlip_adj_of_ne G' hxz x' y').mp h' with ⟨hG', _⟩ | heq
    · exact hinv.2.2.1 x' hx' y' hy' hG'
    · exact False.elim (hne_RN hx' hy' heq)
  · have hne : s(x', z') ≠ s(x, y) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h, _⟩
      · exact ne_of_disj h0N hz' hy h
      · exact ne_of_disj h0N hx' hy h
    have hnG' : ¬ G'.Adj x' z' := fun hG' ↦
      hn' ((hingeFlip_adj_of_ne G' hxz x' z').mpr (Or.inl ⟨hG', hne⟩))
    exact hinv.2.2.2.1 x' hx' z' hz' hnG'
  · rcases (hingeFlip_adj_of_ne G' hxz x' y').mp h' with ⟨hG', _⟩ | heq
    · exact hinv.2.2.2.2.1 x' hx' y' hy' hG'
    · exact False.elim (hne_RN (mem_caseTwoR0Star_iff.mpr (Or.inr hx')) hy' heq)
  · have hne : s(u, w) ≠ s(x, z) := fun hs ↦ by
      have huRi := caseTwoRi0_subset_refinedRi G p q vᵢ hu
      have hwRi := caseTwoRi0_subset_refinedRi G p q vᵢ hw
      rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
        exact Finset.disjoint_left.mp (disjoint_refinedR0_refinedRi G p q vᵢ) hx0 (by assumption)
    rcases (hingeFlip_adj_of_ne G' hxz u w).mp h' with ⟨hG', _⟩ | heq
    · exact hinv.2.2.2.2.2.1 u hu w hw hnot hG'
    · exact hne heq
  · exact (sum_ncard_hingeFlip G' hyz hxz hxy hnxz).trans hinv.2.2.2.2.2.2.1
  · obtain ⟨_, hc2_v⟩ := ncard_ge_c2_of_adj_outside_jmsR hD hG hout_R hvR
    refine ⟨hc2_v, ?_⟩
    obtain ⟨hy_deg, hz_deg, hrest_deg⟩ := hingeFlip_ncard_neighborSet G' hyz hxz hxy hnxz
    by_cases hvy : v = y
    · subst hvy; rw [hy_deg]; have := (hinv.2.2.2.2.2.2.2 v hyR).2; omega
    · by_cases hvz : v = z
      · subst hvz
        exact caseTwoInv_hingeFlip_R0Star_upper hD hG hnb hno11 hvᵢK hRi_adj hinv
          hx hz hy hxz hxy hnxz
      · rw [hrest_deg v hvy hvz]; exact (hinv.2.2.2.2.2.2.2 v hvR).2

/-- Any graph `G_m` reachable from `caseTwoUpwardGraph G p q vᵢ` by Step 2 downward twists
satisfies `CaseTwoInv`. -/
theorem caseTwoInv_of_isCaseTwoDownwardTwist {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q vᵢ : Fin n} {G G_m : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs) (hvᵢK : vᵢ ∈ jmsK G p)
    (hRi_adj : ∃ a ∈ refinedRi G p q vᵢ, ∃ b ∈ refinedRi G p q vᵢ, G.Adj a b)
    (hm : IsCaseTwoDownwardTwist (caseTwoUpwardGraph G p q vᵢ) G p q vᵢ G_m) :
    CaseTwoInv c₁ c₂ G p q vᵢ G_m := by
  induction hm with
  | refl => exact caseTwoInv_upwardGraph hD hG hnb hno11 hvᵢK hRi_adj
  | step _ hstep ih => exact caseTwoInv_hingeFlip hD hG hnb hno11 hvᵢK hRi_adj ih hstep

private noncomputable def caseTwoCrossEdgeCard {n : ℕ} (G' G : SimpleGraph (Fin n))
    (p q vᵢ : Fin n) : ℕ := by
  classical
  exact ((caseTwoR0Star G p q vᵢ ×ˢ caseTwoRNStar G p q vᵢ).filter
    fun pr ↦ G'.Adj pr.1 pr.2).card

private lemma caseTwoCrossEdgeCard_hingeFlip_lt {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {p q vᵢ x z y : Fin n} (hx : x ∈ caseTwoR0Star G p q vᵢ) (hz : z ∈ caseTwoR0Star G p q vᵢ)
    (hy : y ∈ caseTwoRNStar G p q vᵢ) (hxz : x ≠ z) (hxy : G'.Adj x y) :
    caseTwoCrossEdgeCard (hingeFlip G' x y z) G p q vᵢ < caseTwoCrossEdgeCard G' G p q vᵢ := by
  classical
  let E' := (caseTwoR0Star G p q vᵢ ×ˢ caseTwoRNStar G p q vᵢ).filter fun pr ↦ G'.Adj pr.1 pr.2
  let E'' := (caseTwoR0Star G p q vᵢ ×ˢ caseTwoRNStar G p q vᵢ).filter
    fun pr ↦ (hingeFlip G' x y z).Adj pr.1 pr.2
  have hdisj := disjoint_caseTwoR0Star_caseTwoRNStar G p q vᵢ
  have hmem : (x, y) ∈ E' := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  have hsub : E'' = E'.erase (x, y) := by
    ext pr
    simp only [E'', E', Finset.mem_erase, Finset.mem_filter, Finset.mem_product,
      hingeFlip_adj_of_ne G' hxz]
    constructor
    · rintro ⟨⟨ha0, hbN⟩, ⟨hG', hne⟩ | heq⟩
      · exact ⟨fun hpr ↦ hne (by rw [hpr]), ⟨ha0, hbN⟩, hG'⟩
      · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;>
          exact False.elim (ne_of_disj hdisj (by assumption) hbN h.symm)
    · rintro ⟨hne_pr, ⟨ha0, hbN⟩, hG'⟩
      refine ⟨⟨ha0, hbN⟩, Or.inl ⟨hG', fun hs ↦ ?_⟩⟩
      rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, _⟩
      · exact hne_pr (Prod.ext ha hb)
      · exact ne_of_disj hdisj ha0 hy ha
  change E''.card < E'.card
  rw [hsub, Finset.card_erase_of_mem hmem]
  exact Nat.pred_lt (Finset.card_ne_zero_of_mem hmem)

/-- Existence of a terminal graph `G_m` reachable from `caseTwoUpwardGraph G p q vᵢ` by Step 2
downward twists, satisfying `CaseTwoInv` and admitting no further downward-twist steps. -/
theorem exists_caseTwo_terminal {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q vᵢ : Fin n} {G : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs) (hvᵢK : vᵢ ∈ jmsK G p)
    (hRi_adj : ∃ a ∈ refinedRi G p q vᵢ, ∃ b ∈ refinedRi G p q vᵢ, G.Adj a b) :
    ∃ G_m : SimpleGraph (Fin n),
      IsCaseTwoDownwardTwist (caseTwoUpwardGraph G p q vᵢ) G p q vᵢ G_m ∧
      CaseTwoInv c₁ c₂ G p q vᵢ G_m ∧
      ∀ x ∈ caseTwoR0Star G p q vᵢ, ∀ z ∈ caseTwoR0Star G p q vᵢ,
        ∀ y ∈ caseTwoRNStar G p q vᵢ, x ≠ z → G_m.Adj x y → G_m.Adj x z := by
  suffices hrec : ∀ k : ℕ, ∀ G' : SimpleGraph (Fin n),
      IsCaseTwoDownwardTwist (caseTwoUpwardGraph G p q vᵢ) G p q vᵢ G' →
      caseTwoCrossEdgeCard G' G p q vᵢ = k → ∃ G_m : SimpleGraph (Fin n),
        IsCaseTwoDownwardTwist (caseTwoUpwardGraph G p q vᵢ) G p q vᵢ G_m ∧
        ∀ x ∈ caseTwoR0Star G p q vᵢ, ∀ z ∈ caseTwoR0Star G p q vᵢ,
          ∀ y ∈ caseTwoRNStar G p q vᵢ, x ≠ z → G_m.Adj x y → G_m.Adj x z by
    obtain ⟨G_m, hm, hterm⟩ := hrec (caseTwoCrossEdgeCard (caseTwoUpwardGraph G p q vᵢ) G p q vᵢ)
      (caseTwoUpwardGraph G p q vᵢ) IsCaseTwoDownwardTwist.refl rfl
    exact ⟨G_m, hm, caseTwoInv_of_isCaseTwoDownwardTwist hD hG hnb hno11 hvᵢK hRi_adj hm, hterm⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G' hreach hk
    by_cases hterm : ∀ x ∈ caseTwoR0Star G p q vᵢ, ∀ z ∈ caseTwoR0Star G p q vᵢ,
        ∀ y ∈ caseTwoRNStar G p q vᵢ, x ≠ z → G'.Adj x y → G'.Adj x z
    · exact ⟨G', hreach, hterm⟩
    · push Not at hterm
      obtain ⟨x, hx, z, hz, y, hy, hxz, hxy, hnxz⟩ := hterm
      have hlt := caseTwoCrossEdgeCard_hingeFlip_lt hx hz hy hxz hxy
      rw [hk] at hlt
      exact ih (caseTwoCrossEdgeCard (hingeFlip G' x y z) G p q vᵢ) hlt (hingeFlip G' x y z)
        (IsCaseTwoDownwardTwist.step hreach ⟨x, hx, z, hz, y, hy, hxz, hxy, hnxz, rfl⟩) rfl

/-- Any graph `G'` satisfying `CaseTwoInv` has depressed degree sequence in
`simpleRegion n σ c₁ c₂` and realizes its corresponding perturbed sequence. -/
theorem caseTwo_depressSeq_mem_simpleRegion_of_inv {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q vᵢ : Fin n} {G G' : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs) (hvᵢK : vᵢ ∈ jmsK G p)
    (hRi_adj : ∃ a ∈ refinedRi G p q vᵢ, ∃ b ∈ refinedRi G p q vᵢ, G.Adj a b)
    (hinv : CaseTwoInv c₁ c₂ G p q vᵢ G') :
    depressSeq (fun v ↦ (G'.neighborSet v).ncard) p q ∈ simpleRegion n σ c₁ c₂ ∧
      G' ∈ realizations (perturbSeq (depressSeq (fun v ↦ (G'.neighborSet v).ncard) p q) p q) := by
  have hSR := (jms_disjoint_jmsR_and_union_eq_univ G p q).1
  have hno7 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 7 p q vs :=
    fun ⟨vs, hvs⟩ ↦ hno11 ⟨vs, hvs.mono (by decide)⟩
  have hSK' : Disjoint (jmsS p q) (jmsK G p) :=
    (jms_initial_structure hnb hno7).2.2.2.2.2.2.2.2.2.2.1
  let D'_star : Fin n → ℕ := fun v ↦ ((caseTwoUpwardGraph G p q vᵢ).neighborSet v).ncard
  let D'_m : Fin n → ℕ := fun v ↦ (G'.neighborSet v).ncard
  let D'' : Fin n → ℕ := depressSeq D'_m p q
  have hstar_dep := caseTwoUpwardGraph_depressSeq_mem_simpleRegion hD hG hnb hno11 hvᵢK hRi_adj
  have hp_notR : p ∉ jmsR G p q := Finset.disjoint_left.mp hSR (mem_jmsS_iff.mpr (Or.inl rfl))
  have hq_notR : q ∉ jmsR G p q := Finset.disjoint_left.mp hSR (mem_jmsS_iff.mpr (Or.inr rfl))
  have hD'_pq : ∀ s ∈ jmsS p q, D'_m s = perturbSeq D p q s := fun s hs ↦ by
    have hs_notR : s ∉ jmsR G p q := Finset.disjoint_left.mp hSR hs
    rw [show D'_m s = (G'.neighborSet s).ncard from rfl, hinv.neighborSet_of_notMem_jmsR hs_notR,
      caseTwoUpwardGraph_neighborSet_of_notMem
        (fun h ↦ hs_notR (refinedRi_subset_jmsR G p q vᵢ h)) (ne_of_disj hSK' hs hvᵢK),
      mem_realizations_iff.mp hG s]
  have hD'_p : D'_m p = perturbSeq D p q p := hD'_pq p (mem_jmsS_iff.mpr (Or.inl rfl))
  have hD'_q : D'_m q = perturbSeq D p q q := hD'_pq q (mem_jmsS_iff.mpr (Or.inr rfl))
  have hD_deg := (mem_simpleRegion_iff.mp hD).1
  have hp1 : 1 ≤ D'_m p := by have := hD_deg.pos p; rw [hD'_p, perturbSeq_apply]; omega
  have hq1 : 1 ≤ D'_m q := by have := hD_deg.pos q; rw [hD'_q, perturbSeq_apply]; omega
  have hpq2 : p = q → 2 ≤ D'_m p := fun hpq ↦ by
    subst hpq; have := hD_deg.pos p; rw [hD'_p, perturbSeq_apply_self]; omega
  have hsum : ∑ i, D'' i = σ := by
    have hs1 := sum_depressSeq D'_m hp1 hq1 hpq2
    have hs4 : ∑ i : Fin n, (G.neighborSet i).ncard = σ + 2 := by
      rw [Finset.sum_congr rfl (fun i _ ↦ mem_realizations_iff.mp hG i), sum_perturbSeq,
        (mem_simpleRegion_iff.mp hD).2.2]
    change ∑ i, D'' i + 2 = ∑ i : Fin n, (G'.neighborSet i).ncard at hs1
    rw [hinv.2.2.2.2.2.2.1, caseTwoUpwardGraph_sum_ncard_eq (G := G) (p := p) (q := q) hvᵢK,
      hs4] at hs1
    omega
  have heven : Even (∑ i, D'' i) := by
    rw [hsum, ← (mem_simpleRegion_iff.mp hD).2.2]; exact hD_deg.even_sum
  have hall : ∀ v, (1 ≤ D'' v ∧ D'' v < n) ∧ (c₂ ≤ D'' v ∧ D'' v ≤ c₁) := fun v ↦ by
    by_cases hvR : v ∈ jmsR G p q
    · have hvp : v ≠ p := fun h ↦ hp_notR (h ▸ hvR)
      have hvq : v ≠ q := fun h ↦ hq_notR (h ▸ hvR)
      have hD''_eq : D'' v = D'_m v := by simp [D'', depressSeq_apply, hvp, hvq]
      have hge1 := (ncard_ge_c2_of_adj_outside_jmsR hD hG hinv.1 hvR).1
      have hlt_n : D'_m v < n := by
        have hle := Set.ncard_le_ncard (s := G'.neighborSet v) (fun w hw ↦
          Finset.mem_erase.mpr ⟨(G'.ne_of_adj hw).symm, Finset.mem_univ w⟩) (Set.toFinite _)
        rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, Fintype.card_fin] at hle
        have := hD_deg.lt v; change D'_m v ≤ n - 1 at hle; omega
      rw [hD''_eq]; exact ⟨⟨hge1, hlt_n⟩, hinv.2.2.2.2.2.2.2 v hvR⟩
    · have hdeg_eq : D'_m v = D'_star v := by
        rw [show D'_m v = (G'.neighborSet v).ncard from rfl, hinv.neighborSet_of_notMem_jmsR hvR]
      have hD''_eq : D'' v = depressSeq D'_star p q v := by
        simp only [D'', depressSeq_apply, hdeg_eq]
      rw [hD''_eq]; have hsd := mem_simpleRegion_iff.mp hstar_dep
      exact ⟨⟨hsd.1.pos v, hsd.1.lt v⟩, hsd.2.1 v⟩
  refine ⟨(mem_simpleRegion_iff).mpr ⟨(isDegreeSeq_iff _).mpr ⟨fun v ↦ (hall v).1, heven⟩,
    fun v ↦ (hall v).2, hsum⟩, ?_⟩
  rw [perturbSeq_depressSeq D'_m hp1 hq1 hpq2, mem_realizations_iff]; exact fun _ ↦ rfl

end DownwardTwist

/-! ### Terminal set `R_K`, completeness, and hostile configuration (Lemmas 2.20–2.21) -/

section CaseTwoTerminal

/-- The subset `R_K = Γ_{G_m}(R_N^⋆) ∩ R_0^⋆` of `caseTwoR0Star G p q vᵢ` consisting of vertices
having at least one neighbor in `caseTwoRNStar G p q vᵢ` in `G_m`. -/
noncomputable def caseTwoRK {n : ℕ} (G_m G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    Finset (Fin n) := by
  classical
  exact (caseTwoR0Star G p q vᵢ).filter fun r ↦ ∃ y ∈ caseTwoRNStar G p q vᵢ, G_m.Adj r y

/-- Definitional equation for `caseTwoRK` under classical decidability. -/
theorem caseTwoRK_def {n : ℕ} (G_m G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    caseTwoRK G_m G p q vᵢ =
      @Finset.filter (Fin n) (fun r ↦ ∃ y ∈ caseTwoRNStar G p q vᵢ, G_m.Adj r y)
        (Classical.decPred _) (caseTwoR0Star G p q vᵢ) := by
  classical ext r; simp [caseTwoRK]

/-- Membership in `caseTwoRK G_m G p q vᵢ`. -/
@[simp, grind =]
theorem mem_caseTwoRK_iff {n : ℕ} {G_m G : SimpleGraph (Fin n)} {p q vᵢ r : Fin n} :
    r ∈ caseTwoRK G_m G p q vᵢ ↔
      r ∈ caseTwoR0Star G p q vᵢ ∧ ∃ y ∈ caseTwoRNStar G p q vᵢ, G_m.Adj r y := by
  classical simp [caseTwoRK]

/-- `caseTwoRK G_m G p q vᵢ ⊆ caseTwoR0Star G p q vᵢ`. -/
theorem caseTwoRK_subset_caseTwoR0Star {n : ℕ} (G_m G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    caseTwoRK G_m G p q vᵢ ⊆ caseTwoR0Star G p q vᵢ :=
  fun _ h ↦ (mem_caseTwoRK_iff.mp h).1

/-- For any graph `G_m` satisfying `CaseTwoInv`, `caseTwoRK G_m G p q vᵢ ⊆ refinedR0 G p q`. -/
theorem caseTwoRK_subset_refinedR0 {n c₁ c₂ : ℕ} {G G_m : SimpleGraph (Fin n)}
    {p q vᵢ : Fin n} (hinv : CaseTwoInv c₁ c₂ G p q vᵢ G_m) :
    caseTwoRK G_m G p q vᵢ ⊆ refinedR0 G p q := fun _ h ↦ by
  obtain ⟨hr0s, y, hyN, hry⟩ := mem_caseTwoRK_iff.mp h
  exact hinv.mem_refinedR0_of_adj hr0s hyN hry

/-- Completeness of `(caseTwoR0Star G p q vᵢ).erase r` inside `G_m.neighborSet r` for every
`r ∈ caseTwoRK G_m G p q vᵢ` when `G_m` admits no further downward-twist steps. -/
theorem caseTwoRK_adj_caseTwoR0Star {n : ℕ} {G G_m : SimpleGraph (Fin n)}
    {p q vᵢ r : Fin n}
    (hterm : ∀ x ∈ caseTwoR0Star G p q vᵢ, ∀ z ∈ caseTwoR0Star G p q vᵢ,
      ∀ y ∈ caseTwoRNStar G p q vᵢ, x ≠ z → G_m.Adj x y → G_m.Adj x z)
    (hr : r ∈ caseTwoRK G_m G p q vᵢ) :
    ((caseTwoR0Star G p q vᵢ).erase r : Set (Fin n)) ⊆ G_m.neighborSet r := by
  obtain ⟨hr0s, y, hyN, hry⟩ := mem_caseTwoRK_iff.mp hr
  intro z hz
  rw [Finset.mem_coe, Finset.mem_erase] at hz
  exact hterm r hr0s z hz.2 y hyN hz.1.symm hry

/-- For a terminal graph `G_m` satisfying `CaseTwoInv` with no remaining Step 2 downward-twist
steps, `(jmsK G p ∪ caseTwoRK G_m G p q vᵢ, jmsY G p ∪ caseTwoRNStar G p q vᵢ,
caseTwoR0Star G p q vᵢ \ caseTwoRK G_m G p q vᵢ)` is a hostile configuration relative to
`(p, q)` in `G_m`. -/
theorem isHostileConfiguration_caseTwo_terminal {n c₁ c₂ : ℕ} {G G_m : SimpleGraph (Fin n)}
    {p q vᵢ : Fin n} (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs) (hvᵢK : vᵢ ∈ jmsK G p)
    (hRi_adj : ∃ a ∈ refinedRi G p q vᵢ, ∃ b ∈ refinedRi G p q vᵢ, G.Adj a b)
    (hinv : CaseTwoInv c₁ c₂ G p q vᵢ G_m)
    (hterm : ∀ x ∈ caseTwoR0Star G p q vᵢ, ∀ z ∈ caseTwoR0Star G p q vᵢ,
      ∀ y ∈ caseTwoRNStar G p q vᵢ, x ≠ z → G_m.Adj x y → G_m.Adj x z) :
    IsHostileConfiguration G_m p q (jmsK G p ∪ caseTwoRK G_m G p q vᵢ)
      (jmsY G p ∪ caseTwoRNStar G p q vᵢ)
      (caseTwoR0Star G p q vᵢ \ caseTwoRK G_m G p q vᵢ) := by
  have hno7 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 7 p q vs :=
    fun ⟨vs, hvs⟩ ↦ hno11 ⟨vs, hvs.mono (by decide)⟩
  obtain ⟨_, hSY, _, hSR, _, _, _, _, hYR, _, hSK, hKY, hKR, huniv, _, hY_indep, hK_clique,
    hYR_nadj, _⟩ := jms_initial_structure hnb hno7
  have h0N := disjoint_caseTwoR0Star_caseTwoRNStar G p q vᵢ
  have hRK_0s := caseTwoRK_subset_caseTwoR0Star G_m G p q vᵢ
  have hRK_R : caseTwoRK G_m G p q vᵢ ⊆ jmsR G p q :=
    hRK_0s.trans (caseTwoR0Star_subset_jmsR G p q vᵢ)
  have hNs_R : caseTwoRNStar G p q vᵢ ⊆ jmsR G p q := caseTwoRNStar_subset_jmsR G p q vᵢ
  have hR'_0s : caseTwoR0Star G p q vᵢ \ caseTwoRK G_m G p q vᵢ ⊆ caseTwoR0Star G p q vᵢ :=
    Finset.sdiff_subset
  have hR'_R : caseTwoR0Star G p q vᵢ \ caseTwoRK G_m G p q vᵢ ⊆ jmsR G p q :=
    hR'_0s.trans (caseTwoR0Star_subset_jmsR G p q vᵢ)
  have hRpart := caseTwoR0Star_union_caseTwoRNStar hnb hno11 hvᵢK hRi_adj
  have hG_star_not_R : ∀ u v, u ∉ jmsR G p q → v ∉ caseTwoRi0 G p q vᵢ →
      ((caseTwoUpwardGraph G p q vᵢ).Adj u v ↔ G.Adj u v) := fun u v hu_notR hv_noti0 ↦ by
    rw [caseTwoUpwardGraph_adj]
    refine ⟨?_, fun hG_uv ↦ ⟨hG_uv.ne, Or.inl ⟨hG_uv, fun y hy heq ↦ ?_⟩⟩⟩
    · rintro ⟨_, ⟨hG_uv, _⟩ | ⟨y, hy, heq⟩⟩
      · exact hG_uv
      · have hyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ hy)
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact False.elim (hu_notR hyR)
        · exact False.elim (hv_noti0 hy)
    · have hyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ hy)
      have hpyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoParent_mem_refinedRi hy)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hu_notR (by assumption)
  have hnb_out : ∀ w, w ∉ jmsR G p q → w ≠ vᵢ → G_m.neighborSet w = G.neighborSet w :=
    fun w hwR hwv ↦ (hinv.neighborSet_of_notMem_jmsR hwR).trans
      (caseTwoUpwardGraph_neighborSet_of_notMem (fun h ↦ hwR (refinedRi_subset_jmsR G p q vᵢ h))
        hwv)
  have hRK_disj : Disjoint (caseTwoRK G_m G p q vᵢ)
      (caseTwoR0Star G p q vᵢ \ caseTwoRK G_m G p q vᵢ) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1
  simp only [isHostileConfiguration_iff, ← jmsS_def p q]
  refine ⟨Finset.disjoint_union_right.mpr ⟨hSK, hSR.mono_right hRK_R⟩,
    Finset.disjoint_union_right.mpr ⟨hSY, hSR.mono_right hNs_R⟩,
    hSR.mono_right hR'_R,
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hKY, hKR.mono_right hNs_R⟩,
      Finset.disjoint_union_right.mpr ⟨hYR.symm.mono_left hRK_R, h0N.mono_left hRK_0s⟩⟩,
    Finset.disjoint_union_left.mpr ⟨hKR.mono_right hR'_R, hRK_disj⟩,
    Finset.disjoint_union_left.mpr ⟨hYR.mono_right hR'_R, h0N.symm.mono_right hR'_0s⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext v
    have hv : v ∈ jmsS p q ∪ jmsK G p ∪ jmsY G p ∪ jmsR G p q := huniv ▸ Finset.mem_univ v
    rw [← hRpart, ← Finset.union_sdiff_of_subset hRK_0s] at hv
    simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hv ⊢
    tauto
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_union] at ha hb
    rcases ha with haK | haRK <;> rcases hb with hbK | hbRK
    · have ha_notR : a ∉ jmsR G p q := Finset.disjoint_left.mp hKR haK
      have hb_noti0 : b ∉ caseTwoRi0 G p q vᵢ := fun h ↦ Finset.disjoint_left.mp hKR hbK
        (refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ h))
      rw [hinv.1 a b (Or.inl ha_notR), hG_star_not_R a b ha_notR hb_noti0]
      exact hK_clique haK hbK hab
    · exact (hinv.adj_jmsK_of_mem_caseTwoR0Star (hRK_0s hbRK) haK).symm
    · exact hinv.adj_jmsK_of_mem_caseTwoR0Star (hRK_0s haRK) hbK
    · exact caseTwoRK_adj_caseTwoR0Star hterm haRK
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hab.symm, hRK_0s hbRK⟩))
  · intro x hx r hr
    simp only [Finset.mem_union] at hx
    rcases hx with hxK | hxRK
    · exact (hinv.adj_jmsK_of_mem_caseTwoR0Star (hR'_0s hr) hxK).symm
    · have hne : r ≠ x := fun heq ↦ (Finset.mem_sdiff.mp hr).2 (heq ▸ hxRK)
      exact caseTwoRK_adj_caseTwoR0Star hterm hxRK
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hR'_0s hr⟩))
  · have hY_not_adj : ∀ a ∈ jmsY G p, ∀ b, b ∉ caseTwoRi0 G p q vᵢ → ¬ G.Adj a b →
        ¬ G_m.Adj a b := fun a haY b hbi0 hnab ↦ by
      have haR := Finset.disjoint_left.mp hYR haY
      rwa [hinv.1 a b (Or.inl haR), hG_star_not_R a b haR hbi0]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_union] at ha hb
    rcases ha with haY | haNs <;> rcases hb with hbY | hbNs
    · exact hY_not_adj a haY b (fun h ↦ Finset.disjoint_left.mp hYR hbY
        (refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ h)))
        (hY_indep haY hbY hab)
    · exact hY_not_adj a haY b (fun h ↦ Finset.disjoint_left.mp h0N
        (mem_caseTwoR0Star_iff.mpr (Or.inr h)) hbNs) (hYR_nadj a haY b (hNs_R hbNs))
    · exact fun hadj ↦ hY_not_adj b hbY a (fun h ↦ Finset.disjoint_left.mp h0N
        (mem_caseTwoR0Star_iff.mpr (Or.inr h)) haNs) (hYR_nadj b hbY a (hNs_R haNs)) hadj.symm
    · exact hinv.isIndepSet_caseTwoRNStar hnb hno11 hvᵢK haNs hbNs hab
  · intro y hy r hr
    simp only [Finset.mem_union] at hy
    rcases hy with hyY | hyNs
    · change r ∉ G_m.neighborSet y
      rw [hnb_out y (Finset.disjoint_left.mp hYR hyY) (ne_of_disj hKY.symm hyY hvᵢK),
        mem_neighborSet]
      exact hYR_nadj y hyY r (hR'_R hr)
    · rw [G_m.adj_comm]; intro hadj
      have hr' := Finset.mem_sdiff.mp hr
      exact hr'.2 (mem_caseTwoRK_iff.mpr ⟨hr'.1, y, hyNs, hadj⟩)
  · intro w hw
    have hnb_s : ∀ s ∈ jmsS p q, G_m.neighborSet s = G.neighborSet s := fun s hs ↦
      hnb_out s (Finset.disjoint_left.mp hSR hs) (ne_of_disj hSK hs hvᵢK)
    have hw_G : G.Adj p w ∨ G.Adj q w := by
      rcases hw with hp | hq
      · exact Or.inl ((mem_neighborSet _ _ _).mp (hnb_s p (mem_jmsS_iff.mpr (Or.inl rfl)) ▸ hp))
      · exact Or.inr ((mem_neighborSet _ _ _).mp (hnb_s q (mem_jmsS_iff.mpr (Or.inr rfl)) ▸ hq))
    exact Finset.mem_union_left _ (mem_jmsK_iff.mpr (Or.inl (mem_jmsX_of_adj_or_adj hnb hw_G)))

/-- Main Case II theorem: when `D ∈ simpleRegion n σ c₁ c₂`, `G ∈ realizations (perturbSeq D p q)`,
`G.neighborSet p = G.neighborSet q`, `G` has no `11`-witness trail between `p` and `q`,
`vᵢ ∈ jmsK G p`, and `refinedRi G p q vᵢ` contains an edge, Steps 1 and 2 produce a degree sequence
`D'' ∈ simpleRegion n σ c₁ c₂` and a realization `G_m ∈ realizations (perturbSeq D'' p q)`
admitting a hostile configuration `(jmsK G p ∪ caseTwoRK G_m G p q vᵢ,
jmsY G p ∪ caseTwoRNStar G p q vᵢ, caseTwoR0Star G p q vᵢ \ caseTwoRK G_m G p q vᵢ)`. -/
theorem exists_caseTwo_terminal_hostile {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q vᵢ : Fin n} {G : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs) (hvᵢK : vᵢ ∈ jmsK G p)
    (hRi_adj : ∃ a ∈ refinedRi G p q vᵢ, ∃ b ∈ refinedRi G p q vᵢ, G.Adj a b) :
    ∃ (D'' : Fin n → ℕ) (G_m : SimpleGraph (Fin n)),
      D'' ∈ simpleRegion n σ c₁ c₂ ∧
      G_m ∈ realizations (perturbSeq D'' p q) ∧
      IsHostileConfiguration G_m p q (jmsK G p ∪ caseTwoRK G_m G p q vᵢ)
        (jmsY G p ∪ caseTwoRNStar G p q vᵢ)
        (caseTwoR0Star G p q vᵢ \ caseTwoRK G_m G p q vᵢ) := by
  obtain ⟨G_m, _, hinv, hterm⟩ := exists_caseTwo_terminal hD hG hnb hno11 hvᵢK hRi_adj
  obtain ⟨hD'', hG_m⟩ :=
    caseTwo_depressSeq_mem_simpleRegion_of_inv hD hG hnb hno11 hvᵢK hRi_adj hinv
  exact ⟨_, G_m, hD'', hG_m,
    isHostileConfiguration_caseTwo_terminal hnb hno11 hvᵢK hRi_adj hinv hterm⟩

end CaseTwoTerminal

/-! ### Concrete `[Nontrivial]` witnesses on `Fin 8` -/

section Witnesses

private lemma ncard_neighborSet_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin n → Fin n → Prop) [DecidableRel r] (hr : ∀ v w, G.Adj v w ↔ r v w) (v : Fin n) :
    (G.neighborSet v).ncard = (Finset.univ.filter (r v)).card := by
  rw [show G.neighborSet v = ↑(Finset.univ.filter (r v)) by ext; simp [mem_neighborSet, hr],
    Set.ncard_coe_finset]

private lemma jmsX_eq_filter {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n → Fin n → Prop)
    [DecidableRel r] (hr : ∀ a b, G.Adj a b ↔ r a b) (y : Fin n) :
    jmsX G y = Finset.univ.filter (r y) := by
  ext z; simp [mem_jmsX_iff, hr]

private lemma not_isGraphical_of_subset_sum_cap {n : ℕ} {D : Fin n → ℕ} (B : Finset (Fin n))
    (hsum : B.card * (B.card - 1) + ∑ a ∈ Bᶜ, min (D a) B.card < ∑ b ∈ B, D b) :
    ¬ IsGraphical D := by
  classical
  intro hgr
  obtain ⟨H, hH⟩ := nonempty_realizations_iff_isGraphical.mpr hgr
  rw [mem_realizations_iff] at hH
  let N : Fin n → Finset (Fin n) := fun w ↦ Finset.univ.filter (H.Adj w ·)
  have hcard : ∀ w, (N w).card = D w := fun w ↦ by
    rw [← Set.ncard_coe_finset, show (N w : Set _) = H.neighborSet w by ext; simp [N], hH w]
  have hsplit : ∑ b ∈ B, D b = ∑ b ∈ B, (N b ∩ B).card + ∑ b ∈ B, (N b \ B).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← hcard b, Finset.card_inter_add_card_sdiff]
  have hinner : ∑ b ∈ B, (N b ∩ B).card ≤ B.card * (B.card - 1) := by
    calc ∑ b ∈ B, (N b ∩ B).card
        ≤ ∑ _ ∈ B, (B.card - 1) := Finset.sum_le_sum fun b hb ↦ by
          have hsub : N b ∩ B ⊆ B.erase b := fun z hz ↦ by
            rw [Finset.mem_inter, Finset.mem_filter] at hz
            exact Finset.mem_erase.mpr ⟨fun h ↦ H.loopless.irrefl b (h ▸ hz.1.2), hz.2⟩
          simpa [Finset.card_erase_of_mem hb] using Finset.card_le_card hsub
      _ = B.card * (B.card - 1) := by simp
  have houter : ∑ b ∈ B, (N b \ B).card ≤ ∑ a ∈ Bᶜ, min (D a) B.card := by
    have hrew : ∀ b ∈ B, (N b \ B).card = ∑ a ∈ Bᶜ, if H.Adj b a then (1 : ℕ) else 0 :=
      fun b _ ↦ by
        rw [show N b \ B = Bᶜ.filter (H.Adj b ·) by ext a; simp [N, and_comm], Finset.card_filter]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hle_B : (B.filter (H.Adj · a)).card ≤ B.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hle_D : (B.filter (H.Adj · a)).card ≤ D a := by
      rw [← hcard a]
      exact Finset.card_le_card fun b hb ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.symm⟩
    rw [Finset.card_filter] at hle_B hle_D
    exact le_min hle_D hle_B
  omega

/-- Concrete `[Nontrivial]` Case II witness on `Fin 8` (extending `refined_caseTwo_fin8_witness`)
where Step 1 constructs a strictly different graph `G^⋆ ≠ G` whose depressed degree sequence remains
in `simpleRegion 8 24 6 1`, and `exists_caseTwo_terminal_hostile` produces `D''` and a terminal
hostile realization `G_m ≠ G`. -/
theorem caseTwo_fin8_witness :
    Nontrivial (Fin 8) ∧
      ∃ (D : Fin 8 → ℕ) (G : SimpleGraph (Fin 8)),
        D ∈ simpleRegion 8 24 6 1 ∧
        G ∈ realizations (perturbSeq D 0 1) ∧
        G.neighborSet 0 = G.neighborSet 1 ∧
        (¬ ∃ vs : List (Fin 8), IsWitnessTrail G 11 0 1 vs) ∧
        (5 : Fin 8) ∈ jmsK G 0 ∧
        (6 : Fin 8) ∈ refinedRi G 0 1 5 ∧
        (7 : Fin 8) ∈ refinedRi G 0 1 5 ∧
        G.Adj 6 7 ∧
        caseTwoUpwardGraph G 0 1 5 ≠ G ∧
        depressSeq (fun v ↦ ((caseTwoUpwardGraph G 0 1 5).neighborSet v).ncard) 0 1 ∈
          simpleRegion 8 24 6 1 ∧
        ∃ (D'' : Fin 8 → ℕ) (G_m : SimpleGraph (Fin 8)),
          D'' ∈ simpleRegion 8 24 6 1 ∧
          G_m ∈ realizations (perturbSeq D'' 0 1) ∧
          G_m ≠ G ∧
          IsHostileConfiguration G_m 0 1 (jmsK G 0 ∪ caseTwoRK G_m G 0 1 5)
            (jmsY G 0 ∪ caseTwoRNStar G 0 1 5)
            (caseTwoR0Star G 0 1 5 \ caseTwoRK G_m G 0 1 5) := by
  obtain ⟨hnt, D, G, hD, hG, hnb, hno11, h5Z, h6Ri, h7Ri, h67, _⟩ := refined_caseTwo_fin8_witness
  have h5K : (5 : Fin 8) ∈ jmsK G 0 := mem_jmsK_iff.mpr (Or.inr h5Z)
  have hex_w : ∃ w ∈ refinedRi G 0 1 5, w ∈ caseTwoRi0 G 0 1 5 := by
    by_cases h6 : (6 : Fin 8) ∈ caseTwoRi0 G 0 1 5
    · exact ⟨6, h6Ri, h6⟩
    · have h61 : (6 : Fin 8) ∈ caseTwoRi1 G 0 1 5 := by
        rw [← caseTwoRi1_union_caseTwoRi0 G 0 1 5, Finset.mem_union] at h6Ri
        exact h6Ri.resolve_right h6
      exact ⟨7, h7Ri, (caseTwoParent_eq_of_adj_caseTwoRi1 h61 h7Ri h67).1⟩
  obtain ⟨w, hwRi, hw0⟩ := hex_w
  have hstar_ne : caseTwoUpwardGraph G 0 1 5 ≠ G := fun heq ↦ by
    have hadj := caseTwoUpwardGraph_adj_jmsK_of_mem_caseTwoRi0 hw0 h5K
    rw [heq] at hadj; exact not_adj_of_mem_refinedRi hwRi hadj
  have hstar_dep := caseTwoUpwardGraph_depressSeq_mem_simpleRegion hD hG hnb hno11 h5K
    ⟨6, h6Ri, 7, h7Ri, h67⟩
  obtain ⟨D'', G_m, hD'', hG_m, hhost⟩ :=
    exists_caseTwo_terminal_hostile hD hG hnb hno11 h5K ⟨6, h6Ri, 7, h7Ri, h67⟩
  have hGm_ne : G_m ≠ G := fun heq ↦ by
    rw [heq] at hhost
    have hcon := (isHostileConfiguration_iff _ _ _ _ _ _).mp hhost
    refine not_adj_of_mem_refinedRi hwRi (SimpleGraph.Adj.symm ?_)
    by_cases hwRK : w ∈ caseTwoRK G G 0 1 5
    · exact hcon.2.2.2.2.2.2.2.1 (Finset.mem_coe.mpr (Finset.mem_union_left _ h5K))
        (Finset.mem_coe.mpr (Finset.mem_union_right _ hwRK))
        (ne_of_disj (jms_disjoint_jmsR_and_union_eq_univ G 0 1).2.2.2.2.1 h5K
          (refinedRi_subset_jmsR G 0 1 5 hwRi))
    · exact hcon.2.2.2.2.2.2.2.2.1 5 (Finset.mem_union_left _ h5K) w
        (Finset.mem_sdiff.mpr ⟨mem_caseTwoR0Star_iff.mpr (Or.inr hw0), hwRK⟩)
  exact ⟨hnt, D, G, hD, hG, hnb, hno11, h5K, h6Ri, h7Ri, h67, hstar_ne, hstar_dep,
    D'', G_m, hD'', hG_m, hGm_ne, hhost⟩

private def caseTwoTwistFin8Rel (i j : Fin 8) : Bool :=
  (((i == 2 || i == 3) && i != j) || (i == 0 && j == 1) || (i == 1 && (j == 6 || j == 7)) ||
    (i == 4 && (j == 5 || j == 6)) || (i == 5 && j == 6))

private def caseTwoTwistFin8Graph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun i j ↦ caseTwoTwistFin8Rel i j = true

private lemma caseTwoTwistFin8Graph_adj {u v : Fin 8} :
    caseTwoTwistFin8Graph.Adj u v ↔
      u ≠ v ∧ (caseTwoTwistFin8Rel u v = true ∨ caseTwoTwistFin8Rel v u = true) :=
  SimpleGraph.fromRel_adj _ u v

private lemma caseTwoTwistFin8_jmsX (u : Fin 8) (s : Finset (Fin 8))
    (h : ∀ v : Fin 8,
      (u ≠ v ∧ (caseTwoTwistFin8Rel u v = true ∨ caseTwoTwistFin8Rel v u = true)) ↔ v ∈ s) :
    jmsX caseTwoTwistFin8Graph u = s := by
  ext v; simp only [mem_jmsX_iff, caseTwoTwistFin8Graph_adj, h]

/-- Concrete `[Nontrivial]` Case II witness on `Fin 8` (`p = q = 0`, `D = ![1, 5, 7, 7, 4, 4, 5, 3]`
in `simpleRegion 8 36 7 1`) where BOTH Step 1 (`G^⋆ ≠ G`) AND Step 2 (`G₁ = hingeFlip G^⋆ 6 r 7`,
`G₁ ≠ G^⋆`, achieving hostile configuration `({1, 2, 3}, {r}, {y, 6, 7})`) execute non-trivially,
and `exists_caseTwo_terminal_hostile` produces `D''` and `G_m` with `G_m ≠ G` and `G_m ≠ G^⋆`. -/
theorem caseTwo_nontrivial_step1_step2_fin8_witness :
    Nontrivial (Fin 8) ∧
      ∃ (D : Fin 8 → ℕ) (G G_star G₁ : SimpleGraph (Fin 8)) (r y : Fin 8),
        D ∈ simpleRegion 8 36 7 1 ∧
        G ∈ realizations (perturbSeq D 0 0) ∧
        (¬ ∃ vs : List (Fin 8), IsWitnessTrail G 11 0 0 vs) ∧
        (1 : Fin 8) ∈ jmsK G 0 ∧
        (4 : Fin 8) ∈ refinedRi G 0 0 1 ∧
        (5 : Fin 8) ∈ refinedRi G 0 0 1 ∧
        G.Adj 4 5 ∧
        G_star = caseTwoUpwardGraph G 0 0 1 ∧
        G_star ≠ G ∧
        r ∈ caseTwoRNStar G 0 0 1 ∧
        y ∈ caseTwoR0Star G 0 0 1 ∧
        y ≠ 6 ∧ y ≠ 7 ∧
        IsCaseTwoDownwardTwistStep G 0 0 1 G_star G₁ ∧
        G₁ ≠ G_star ∧
        depressSeq (fun v ↦ (G₁.neighborSet v).ncard) 0 0 ∈ simpleRegion 8 36 7 1 ∧
        G₁ ∈ realizations (perturbSeq
          (depressSeq (fun v ↦ (G₁.neighborSet v).ncard) 0 0) 0 0) ∧
        IsHostileConfiguration G₁ 0 0 {1, 2, 3} {r} {y, 6, 7} ∧
        ∃ (D'' : Fin 8 → ℕ) (G_m : SimpleGraph (Fin 8)),
          D'' ∈ simpleRegion 8 36 7 1 ∧
          G_m ∈ realizations (perturbSeq D'' 0 0) ∧
          G_m ≠ G ∧ G_m ≠ G_star ∧
          IsHostileConfiguration G_m 0 0 (jmsK G 0 ∪ caseTwoRK G_m G 0 0 1)
            (jmsY G 0 ∪ caseTwoRNStar G 0 0 1)
            (caseTwoR0Star G 0 0 1 \ caseTwoRK G_m G 0 0 1) := by
  let D : Fin 8 → ℕ := ![1, 5, 7, 7, 4, 4, 5, 3]
  have hD : D ∈ simpleRegion 8 36 7 1 := by
    rw [mem_simpleRegion_iff, isDegreeSeq_iff]
    exact ⟨⟨fun i ↦ by fin_cases i <;> decide, ⟨18, by decide⟩⟩,
      fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hG : caseTwoTwistFin8Graph ∈ realizations (perturbSeq D 0 0) := by
    rw [mem_realizations_iff]; intro v
    rw [perturbSeq_apply, ncard_neighborSet_eq_card_filter caseTwoTwistFin8Graph _
      fun _ _ ↦ caseTwoTwistFin8Graph_adj]
    fin_cases v <;> decide
  have hnot_gr : ¬ IsGraphical D :=
    not_isGraphical_of_subset_sum_cap ({2, 3} : Finset (Fin 8)) (by decide)
  have hno11 : ¬ ∃ vs : List (Fin 8), IsWitnessTrail caseTwoTwistFin8Graph 11 0 0 vs :=
    fun ⟨vs, hvs⟩ ↦ hnot_gr (nonempty_realizations_iff_isGraphical.mp
      ⟨_, flipTrail_mem_realizations_of_isWitnessTrail hG hvs⟩)
  have hX0 := caseTwoTwistFin8_jmsX 0 {1, 2, 3} (by decide)
  have hX4 := caseTwoTwistFin8_jmsX 4 {2, 3, 5, 6} (by decide)
  have hX5 := caseTwoTwistFin8_jmsX 5 {2, 3, 4, 6} (by decide)
  have hX6 := caseTwoTwistFin8_jmsX 6 {1, 2, 3, 4, 5} (by decide)
  have hX7 := caseTwoTwistFin8_jmsX 7 {1, 2, 3} (by decide)
  have hY0 : jmsY caseTwoTwistFin8Graph 0 = ∅ := by
    ext w; simp only [mem_jmsY_iff, Finset.notMem_empty, iff_false, hX0]
    rw [jmsX_eq_filter caseTwoTwistFin8Graph _ (fun _ _ ↦ caseTwoTwistFin8Graph_adj) w]
    fin_cases w <;> decide
  have hZ0 : jmsZ caseTwoTwistFin8Graph 0 = ∅ := by ext z; simp [mem_jmsZ_iff, hY0]
  have hK0 : jmsK caseTwoTwistFin8Graph 0 = {1, 2, 3} := by rw [jmsK_def, hX0, hZ0]; decide
  have hR00 : jmsR caseTwoTwistFin8Graph 0 0 = {4, 5, 6, 7} := by
    ext w; simp only [mem_jmsR_iff, mem_jmsS_iff, mem_jmsZ_iff, hX0, hY0, Finset.notMem_empty,
      false_and, exists_false]
    fin_cases w <;> decide
  have hR0_eq : refinedR0 caseTwoTwistFin8Graph 0 0 = {6, 7} := by
    ext w; simp only [mem_refinedR0_iff, hR00, hK0, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨hw, hsub⟩
      rcases hw with rfl | rfl | rfl | rfl <;>
        [rw [hX4] at hsub; rw [hX5] at hsub; rw [hX6] at hsub; rw [hX7] at hsub] <;>
        revert hsub <;> decide
    · rcases h with rfl | rfl
      · exact ⟨by decide, by rw [hX6]; decide⟩
      · exact ⟨by decide, by rw [hX7]⟩
  have hRi_eq : refinedRi caseTwoTwistFin8Graph 0 0 1 = {4, 5} := by
    ext w; simp only [mem_refinedRi_iff, hR00, hK0, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨hw, hsub⟩
      rcases hw with rfl | rfl | rfl | rfl <;>
        [rw [hX4] at hsub; rw [hX5] at hsub; rw [hX6] at hsub; rw [hX7] at hsub] <;>
        revert hsub <;> decide
    · rcases h with rfl | rfl
      · exact ⟨by decide, by rw [hX4]; decide⟩
      · exact ⟨by decide, by rw [hX5]; decide⟩
  have hRInf_eq : refinedRInf caseTwoTwistFin8Graph 0 0 = ∅ := by
    ext w; simp only [mem_refinedRInf_iff, hR00, hK0, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl | rfl | rfl) <;> [rw [hX4]; rw [hX5]; rw [hX6]; rw [hX7]] <;> decide
  have h1K : (1 : Fin 8) ∈ jmsK caseTwoTwistFin8Graph 0 := by simp [hK0]
  have h4Ri : (4 : Fin 8) ∈ refinedRi caseTwoTwistFin8Graph 0 0 1 := by simp [hRi_eq]
  have h5Ri : (5 : Fin 8) ∈ refinedRi caseTwoTwistFin8Graph 0 0 1 := by simp [hRi_eq]
  have h45 : caseTwoTwistFin8Graph.Adj 4 5 := by rw [caseTwoTwistFin8Graph_adj]; decide
  obtain ⟨r, hr1, hr45⟩ : ∃ r : Fin 8, r ∈ caseTwoRi1 caseTwoTwistFin8Graph 0 0 1 ∧
      (r = 4 ∨ r = 5) := ⟨_, caseTwoCompRoot_mem_caseTwoRi1 h4Ri,
    by simpa [hRi_eq] using caseTwoCompRoot_mem h4Ri⟩
  obtain ⟨y, hr_eq⟩ : ∃ y : Fin 8, (r = 4 ∧ y = 5) ∨ (r = 5 ∧ y = 4) := by
    rcases hr45 with rfl | rfl <;> [exact ⟨5, Or.inl ⟨rfl, rfl⟩⟩; exact ⟨4, Or.inr ⟨rfl, rfl⟩⟩]
  have ⟨hr_ne6, hr_ne7, hy_ne6, hy_ne7, h1y_ne⟩ :
      r ≠ 6 ∧ r ≠ 7 ∧ y ≠ 6 ∧ y ≠ 7 ∧ (1 : Fin 8) ≠ y := by
    rcases hr_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hy_Ri : y ∈ refinedRi caseTwoTwistFin8Graph 0 0 1 := by
    rcases hr_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [hRi_eq]
  have hry_G : caseTwoTwistFin8Graph.Adj r y := by
    rcases hr_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h45; exact h45.symm]
  have hy0 : y ∈ caseTwoRi0 caseTwoTwistFin8Graph 0 0 1 :=
    (caseTwoParent_eq_of_adj_caseTwoRi1 hr1 hy_Ri hry_G).1
  have hRi1_eq : caseTwoRi1 caseTwoTwistFin8Graph 0 0 1 = {r} := by
    ext w; rw [Finset.mem_singleton]; constructor
    · intro hw1
      have hw45 : w = 4 ∨ w = 5 := by
        simpa [hRi_eq] using caseTwoRi1_subset_refinedRi caseTwoTwistFin8Graph 0 0 1 hw1
      have hwy : w ≠ y := fun heq ↦ Finset.disjoint_left.mp
        (disjoint_caseTwoRi1_caseTwoRi0 caseTwoTwistFin8Graph 0 0 1) hw1 (heq ▸ hy0)
      rcases hr_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw45 with rfl | rfl <;>
        first | rfl | exact absurd rfl hwy
    · rintro rfl; exact hr1
  have hRi0_eq : caseTwoRi0 caseTwoTwistFin8Graph 0 0 1 = {y} := by
    rw [caseTwoRi0_def, hRi_eq, hRi1_eq]
    rcases hr_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hR0s_eq : caseTwoR0Star caseTwoTwistFin8Graph 0 0 1 = {6, 7, y} := by
    rw [caseTwoR0Star_def, hR0_eq, hRi0_eq]
    ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hRNs_eq : caseTwoRNStar caseTwoTwistFin8Graph 0 0 1 = {r} := by
    rw [caseTwoRNStar_def, hRInf_eq, hRi1_eq]; simp
  set G_star := caseTwoUpwardGraph caseTwoTwistFin8Graph 0 0 1
  have hstar_ne : G_star ≠ caseTwoTwistFin8Graph := fun heq ↦ by
    have hadj : G_star.Adj y 1 := caseTwoUpwardGraph_adj_jmsK_of_mem_caseTwoRi0 hy0 h1K
    rw [heq] at hadj; exact not_adj_of_mem_refinedRi hy_Ri hadj
  have h6R0s : (6 : Fin 8) ∈ caseTwoR0Star caseTwoTwistFin8Graph 0 0 1 := by simp [hR0s_eq]
  have h7R0s : (7 : Fin 8) ∈ caseTwoR0Star caseTwoTwistFin8Graph 0 0 1 := by simp [hR0s_eq]
  have hyR0s : y ∈ caseTwoR0Star caseTwoTwistFin8Graph 0 0 1 := by simp [hR0s_eq]
  have hrRNs : r ∈ caseTwoRNStar caseTwoTwistFin8Graph 0 0 1 := by simp [hRNs_eq]
  have hnb_6 : G_star.neighborSet 6 = caseTwoTwistFin8Graph.neighborSet 6 :=
    caseTwoUpwardGraph_neighborSet_of_notMem (by simp [hRi_eq]) (by decide)
  have hnb_7 : G_star.neighborSet 7 = caseTwoTwistFin8Graph.neighborSet 7 :=
    caseTwoUpwardGraph_neighborSet_of_notMem (by simp [hRi_eq]) (by decide)
  have hstar_6r : G_star.Adj 6 r := by
    change r ∈ G_star.neighborSet 6; rw [hnb_6, mem_neighborSet, caseTwoTwistFin8Graph_adj]
    rcases hr_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hstar_n67 : ¬ G_star.Adj 6 7 := by
    change (7 : Fin 8) ∉ G_star.neighborSet 6
    rw [hnb_6, mem_neighborSet, caseTwoTwistFin8Graph_adj]; decide
  have hstar_n7r : ¬ G_star.Adj 7 r := by
    change r ∉ G_star.neighborSet 7; rw [hnb_7, mem_neighborSet, caseTwoTwistFin8Graph_adj]
    rcases hr_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  set G₁ := hingeFlip G_star 6 r 7
  have hstep : IsCaseTwoDownwardTwistStep caseTwoTwistFin8Graph 0 0 1 G_star G₁ :=
    ⟨6, h6R0s, 7, h7R0s, r, hrRNs, by decide, hstar_6r, hstar_n67, rfl⟩
  have hG₁_ne : G₁ ≠ G_star := fun heq ↦ by
    have hn : ¬ G₁.Adj 6 r := by
      rw [hingeFlip_adj_of_ne G_star (by decide)]
      rintro (⟨_, hne⟩ | h7)
      · exact hne rfl
      · rcases Sym2.eq_iff.mp h7 with ⟨_, h⟩ | ⟨h, _⟩
        · exact hr_ne7 h
        · exact absurd h (by decide)
    exact hn (heq.symm ▸ hstar_6r)
  have hinv_star := caseTwoInv_upwardGraph hD hG rfl hno11 h1K ⟨4, h4Ri, 5, h5Ri, h45⟩
  have hinv_1 := caseTwoInv_hingeFlip hD hG rfl hno11 h1K ⟨4, h4Ri, 5, h5Ri, h45⟩ hinv_star hstep
  have hdep_1 := caseTwo_depressSeq_mem_simpleRegion_of_inv hD hG rfl hno11 h1K
    ⟨4, h4Ri, 5, h5Ri, h45⟩ hinv_1
  have hno_edge_1 : ∀ x ∈ caseTwoR0Star caseTwoTwistFin8Graph 0 0 1,
      ∀ w ∈ caseTwoRNStar caseTwoTwistFin8Graph 0 0 1, ¬ G₁.Adj x w := fun x hx w hw ↦ by
    rw [hRNs_eq, Finset.mem_singleton] at hw; subst hw
    rw [hR0s_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [hingeFlip_adj_of_ne G_star (by decide)]
    rintro (⟨hadj, hne⟩ | heq)
    · rcases hx with rfl | rfl | rfl
      · exact hne rfl
      · exact hstar_n7r hadj
      · exact hinv_star.not_adj_caseTwoRi0_caseTwoRNStar hy0 hrRNs hadj
    · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact hr_ne7 h; exact hr_ne6 h]
  have hRK_1 : caseTwoRK G₁ caseTwoTwistFin8Graph 0 0 1 = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨hx0s, w, hwNs, hxw⟩ := mem_caseTwoRK_iff.mp hx; exact hno_edge_1 x hx0s w hwNs hxw
  have hterm_1 : ∀ x ∈ caseTwoR0Star caseTwoTwistFin8Graph 0 0 1,
      ∀ z ∈ caseTwoR0Star caseTwoTwistFin8Graph 0 0 1,
      ∀ w ∈ caseTwoRNStar caseTwoTwistFin8Graph 0 0 1, x ≠ z → G₁.Adj x w → G₁.Adj x z :=
    fun x hx _ _ w hw _ hxw ↦ False.elim (hno_edge_1 x hx w hw hxw)
  have hhost_1 : IsHostileConfiguration G₁ 0 0 {1, 2, 3} {r} {y, 6, 7} := by
    have h := isHostileConfiguration_caseTwo_terminal rfl hno11 h1K ⟨4, h4Ri, 5, h5Ri, h45⟩
      hinv_1 hterm_1
    have hR'_eq : caseTwoR0Star caseTwoTwistFin8Graph 0 0 1 \
        caseTwoRK G₁ caseTwoTwistFin8Graph 0 0 1 = {y, 6, 7} := by
      rw [hRK_1, Finset.sdiff_empty, hR0s_eq]
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rwa [hR'_eq, hK0, hRK_1, hY0, hRNs_eq, Finset.union_empty, Finset.empty_union] at h
  obtain ⟨D'', G_m, hD'', hG_m, hhost_m⟩ :=
    exists_caseTwo_terminal_hostile hD hG rfl hno11 h1K ⟨4, h4Ri, 5, h5Ri, h45⟩
  have hGm_ne_G : G_m ≠ caseTwoTwistFin8Graph := fun heq ↦ by
    rw [heq] at hhost_m
    have hcon := (isHostileConfiguration_iff _ _ _ _ _ _).mp hhost_m
    refine not_adj_of_mem_refinedRi hy_Ri (SimpleGraph.Adj.symm ?_)
    by_cases hyRK : y ∈ caseTwoRK caseTwoTwistFin8Graph caseTwoTwistFin8Graph 0 0 1
    · exact hcon.2.2.2.2.2.2.2.1 (Finset.mem_coe.mpr (Finset.mem_union_left _ h1K))
        (Finset.mem_coe.mpr (Finset.mem_union_right _ hyRK)) h1y_ne
    · exact hcon.2.2.2.2.2.2.2.2.1 1 (Finset.mem_union_left _ h1K) y
        (Finset.mem_sdiff.mpr ⟨hyR0s, hyRK⟩)
  have hGm_ne_star : G_m ≠ G_star := fun heq ↦ by
    rw [heq] at hhost_m
    have hcon := (isHostileConfiguration_iff _ _ _ _ _ _).mp hhost_m
    have h6_in_RK : (6 : Fin 8) ∈ caseTwoRK G_star caseTwoTwistFin8Graph 0 0 1 := by
      by_contra h6_not
      exact hcon.2.2.2.2.2.2.2.2.2.2.1 r (Finset.mem_union_right _ hrRNs) 6
        (Finset.mem_sdiff.mpr ⟨h6R0s, h6_not⟩) hstar_6r.symm
    refine hstar_n67 ?_
    by_cases h7_in_RK : (7 : Fin 8) ∈ caseTwoRK G_star caseTwoTwistFin8Graph 0 0 1
    · exact hcon.2.2.2.2.2.2.2.1 (Finset.mem_coe.mpr (Finset.mem_union_right _ h6_in_RK))
        (Finset.mem_coe.mpr (Finset.mem_union_right _ h7_in_RK)) (by decide)
    · exact hcon.2.2.2.2.2.2.2.2.1 6 (Finset.mem_union_right _ h6_in_RK) 7
        (Finset.mem_sdiff.mpr ⟨h7R0s, h7_in_RK⟩)
  exact ⟨inferInstance, D, caseTwoTwistFin8Graph, G_star, G₁, r, y,
    hD, hG, hno11, h1K, h4Ri, h5Ri, h45, rfl, hstar_ne, hrRNs, hyR0s, hy_ne6, hy_ne7,
    hstep, hG₁_ne, hdep_1.1, hdep_1.2, hhost_1, D'', G_m, hD'', hG_m, hGm_ne_G, hGm_ne_star,
    hhost_m⟩

end Witnesses

end Papers.arxiv_2511_13564
