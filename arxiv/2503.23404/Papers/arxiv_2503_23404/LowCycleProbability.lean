module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23404.ProtocolDecomposition
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low Cycle Probability, Potential Conservation, and Cycle-Ancestor Claim

This module formalizes Lemma 2.10, Equation (2.3), and Claim 2.13 of *Multi-Pass Streaming Lower
Bounds for Approximating Max-Cut* (`arXiv:2503.23404`, `structure_vs_randomness.tex:253-288`,
`structure_vs_randomness.tex:361-454`):

* **Lemma 2.10** (`low_cycle_probability`, `lem:low_cycle_probability`): for a `ζ`-global rectangle
  `R`, the `𝒟_no`-probability of the bad event `badEvent ζ R` (an unconstrained edge falling within
  the active vertex set `N(ζ)`) is at most `𝒟_no(R) * C(2|ζ|, 2) * (8 α K / n)`.
* **Equation (2.3)** (`weighted_potential_le`, `eq:weighted_sum`): weighted average leaf potential
  of a `GlobalProtocol` is bounded by `potential ζ R + 3 * rounds`.
* **Claim 2.13** (`cycle_ancestor_bad_event`, `claim:cycle`): every leaf of a `GlobalProtocol`
  whose restriction has an overlapping edge or a cycle is contained in `badEvent N.zeta N.rect` for
  some ancestor internal node `N` with `|N.zeta| ≤ |L.zeta|`.
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

/-! ### Bad Events and Lemma 2.10 (`structure_vs_randomness.tex:261-288`) -/

section LowCycleProbability

/-- The active vertex set `N(ζ) = ⋃_{i} incidentVertices (supp (ζ i))`
(`structure_vs_randomness.tex:269`). -/
def activeVertices {U : Type*} [Fintype U] [DecidableEq U] {K : ℕ}
    (ζ : Fin K → SignedGraph U) : Finset U :=
  univ.biUnion fun i : Fin K => incidentVertices (supp (ζ i))

theorem mem_activeVertices {U : Type*} [Fintype U] [DecidableEq U] {K : ℕ}
    {ζ : Fin K → SignedGraph U} {u : U} :
    u ∈ activeVertices ζ ↔ ∃ i : Fin K, u ∈ incidentVertices (supp (ζ i)) := by
  simp [activeVertices]

/-- The set of edges whose endpoints both lie inside `S`. -/
def edgesWithin {U : Type*} [Fintype U] [DecidableEq U] (S : Finset U) : Finset (Edge U) :=
  univ.filter fun e => ∀ u, u ∈ e.1 → u ∈ S

theorem mem_edgesWithin {U : Type*} [Fintype U] [DecidableEq U] {S : Finset U} {e : Edge U} :
    e ∈ edgesWithin S ↔ ∀ u, u ∈ e.1 → u ∈ S := by
  simp [edgesWithin]

/-- The number of edges with both endpoints in `S` equals `C(|S|, 2)`. -/
theorem card_edgesWithin {U : Type*} [Fintype U] [DecidableEq U] (S : Finset U) :
    (edgesWithin S).card = S.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 S]
  refine Finset.card_bij (fun e _ => e.1.toFinset) ?_ ?_ ?_
  · intro e he
    rw [mem_powersetCard]
    refine ⟨fun u hu => (mem_edgesWithin.mp he) u (Sym2.mem_toFinset.mp hu),
      Sym2.card_toFinset_of_not_isDiag e.1 e.2⟩
  · intro e₁ _ e₂ _ hEq
    apply Subtype.ext
    rcases e₁ with ⟨s₁, hs₁⟩
    rcases e₂ with ⟨s₂, hs₂⟩
    dsimp only at hEq ⊢
    induction s₁ using Sym2.ind with
    | _ a b =>
      induction s₂ using Sym2.ind with
      | _ c d =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hs₁
        have hcd : c ≠ d := Sym2.mk_isDiag_iff.not.mp hs₂
        have ha : a ∈ s(c, d) :=
          Sym2.mem_toFinset.mp (hEq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b))
        have hb : b ∈ s(c, d) :=
          Sym2.mem_toFinset.mp (hEq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b))
        rw [Sym2.mem_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hab
  · intro T hT
    rcases mem_powersetCard.mp hT with ⟨hTS, hTcard⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hTcard
    refine ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, ?_, ?_⟩
    · rw [mem_edgesWithin]
      intro w hw
      rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact hTS (by simp)
      · exact hTS (by simp)
    · ext w; simp [Sym2.mem_toFinset, Sym2.mem_iff]

/-- The bad event `B(ζ, R)` of tuples `y ∈ rectSet R` for which some player `i` contains an
unconstrained edge `e ∈ supp(y i) \ supp(ζ i)` within `activeVertices ζ`
(`structure_vs_randomness.tex:263, 399-402`). -/
def badEvent {U : Type*} [Fintype U] [DecidableEq U] {m K : ℕ}
    (ζ : Fin K → SignedGraph U) (R : Fin K → Finset (LabeledMatching U m)) :
    Finset (Fin K → LabeledMatching U m) :=
  (rectSet R).filter fun y =>
    ∃ i : Fin K, ∃ e ∈ supp (y i).toFun, e ∉ supp (ζ i) ∧ e ∈ edgesWithin (activeVertices ζ)

theorem mem_badEvent {U : Type*} [Fintype U] [DecidableEq U] {m K : ℕ}
    {ζ : Fin K → SignedGraph U} {R : Fin K → Finset (LabeledMatching U m)}
    {y : Fin K → LabeledMatching U m} :
    y ∈ badEvent ζ R ↔
      y ∈ rectSet R ∧
        ∃ i : Fin K, ∃ e ∈ supp (y i).toFun, e ∉ supp (ζ i) ∧
          e ∈ edgesWithin (activeVertices ζ) := by
  simp [badEvent]

/-- Every nonempty `z`-global set certifies `IsRestriction m z`. -/
theorem isRestriction_of_isGlobalSet_nonempty {U : Type*} [Fintype U] [DecidableEq U] {m : ℕ}
    {z : SignedGraph U} {A : Finset (LabeledMatching U m)}
    (hglob : IsGlobalSet z A) (hne : A.Nonempty) : IsRestriction m z := by
  obtain ⟨y, hy⟩ := hne
  exact ⟨y, (isGlobalSet_iff.mp hglob).1 hy⟩

/-- Every nonempty `ζ`-global rectangle certifies `IsRestriction m (ζ i)` for all `i`. -/
theorem isRestriction_of_isGlobalRect_nonempty {U : Type*} [Fintype U] [DecidableEq U] {m K : ℕ}
    {ζ : Fin K → SignedGraph U} {R : Fin K → Finset (LabeledMatching U m)}
    (hglob : IsGlobalRect ζ R) (hne : ∀ i, (R i).Nonempty) (i : Fin K) :
    IsRestriction m (ζ i) :=
  isRestriction_of_isGlobalSet_nonempty ((isGlobalRect_iff.mp hglob) i) (hne i)

/-- Single-edge density bound in a `z`-global set (`structure_vs_randomness.tex:280-286`). -/
private theorem card_filter_edge_le_of_isGlobalSet {n m : ℕ} {α : ℝ}
    (hn6 : 6 ≤ n) (hmn : 2 * m ≤ n) (hmα : (m : ℝ) ≤ α * (n : ℝ))
    {z : SignedGraph (Fin n)} {A : Finset (LabeledMatching (Fin n) m)}
    (hglob : IsGlobalSet z A) (hz : IsRestriction m z) (hsz : 10 * (supp z).card ≤ n)
    {e : Edge (Fin n)} (he : e ∉ supp z) :
    ((A.filter fun y => e ∈ supp y.toFun).card : ℝ) ≤ (8 * α / (n : ℝ)) * (A.card : ℝ) := by
  classical
  have hα0 : 0 ≤ α := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  by_cases hAe : A = ∅
  · subst hAe; simp
  have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr hAe
  have hAsub : A ⊆ restrictedSpace m z := (isGlobalSet_iff.mp hglob).1
  -- Split `{y ∈ A | e ∈ supp y}` into `y e = .pos` and `y e = .neg`
  let zPos : SignedGraph (Fin n) := Function.update z e .pos
  let zNeg : SignedGraph (Fin n) := Function.update z e .neg
  have hsplit : A.filter (fun y => e ∈ supp y.toFun) ⊆
      (A ∩ restrictedSpace m zPos) ∪ (A ∩ restrictedSpace m zNeg) := by
    intro y hy
    rcases mem_filter.mp hy with ⟨hyA, hey⟩
    have hyz : Subsumes y.toFun z := mem_restrictedSpace.mp (hAsub hyA)
    have hne0 : y.toFun e ≠ .zero := mem_supp.mp hey
    have hmk (s : EdgeLabel) (hs : y.toFun e = s) :
        y ∈ restrictedSpace m (Function.update z e s) := by
      rw [mem_restrictedSpace]
      intro e' he'
      by_cases h' : e' = e
      · subst h'; simp [hs]
      · simp only [Function.update_of_ne h'] at he' ⊢
        exact hyz e' he'
    cases hlbl : y.toFun e
    · exact mem_union_right _ (mem_inter.mpr ⟨hyA, hmk .neg hlbl⟩)
    · exact absurd hlbl hne0
    · exact mem_union_left _ (mem_inter.mpr ⟨hyA, hmk .pos hlbl⟩)
  -- Each sign branch has density `≤ (4 α / n) |A|`
  have hbranch (s : EdgeLabel) (hs : s ≠ .zero) :
      ((A ∩ restrictedSpace m (Function.update z e s)).card : ℝ) ≤
        (4 * α / (n : ℝ)) * (A.card : ℝ) := by
    let z' := Function.update z e s
    by_cases hz' : IsRestriction m z'
    · have hsub' : Subsumes z' z := by
        intro e' he'
        have hne' : e' ≠ e := fun h => he (h ▸ mem_supp.mpr he')
        simp [z', Function.update_of_ne hne']
      have hsupp' : supp z' = insert e (supp z) := by
        ext e'
        simp only [mem_supp, mem_insert, z']
        by_cases h' : e' = e
        · subst h'; simp [hs]
        · simp [h']
      have hcard' : (supp z').card = (supp z).card + 1 := by
        rw [hsupp', card_insert_of_notMem he]
      have hgl := (isGlobalSet_iff.mp hglob).2 z' hz' hsub'
      rw [inter_eq_left.mpr hAsub, hcard', Nat.add_sub_cancel_left, pow_one] at hgl
      have hsp_pos : (0 : ℝ) < ((restrictedSpace m z).card : ℝ) :=
        Nat.cast_pos.mpr hz.card_pos
      have hsp'_pos : (0 : ℝ) < ((restrictedSpace m z').card : ℝ) :=
        Nat.cast_pos.mpr hz'.card_pos
      have hratio_le : ((A ∩ restrictedSpace m z').card : ℝ) ≤
          2 * (((restrictedSpace m z').card : ℝ) / ((restrictedSpace m z).card : ℝ)) * (A.card : ℝ)
            := by
        have h1 := (div_le_iff₀ hsp'_pos).mp hgl
        calc ((A ∩ restrictedSpace m z').card : ℝ)
            ≤ 2 * ((A.card : ℝ) / ((restrictedSpace m z).card : ℝ)) *
                ((restrictedSpace m z').card : ℝ) := h1
          _ = 2 * (((restrictedSpace m z').card : ℝ) / ((restrictedSpace m z).card : ℝ)) *
                (A.card : ℝ) := by ring
      -- Compute `|Ω_{z'}| / |Ω_z| = (1/2) * (m - t) / C(n - 2t, 2)`
      have hratio_eq : ((restrictedSpace m z').card : ℝ) / ((restrictedSpace m z).card : ℝ) =
          (1 / 2 : ℝ) * (((m - (supp z).card : ℕ) : ℝ) /
            (((n - 2 * (supp z).card).choose 2 : ℕ) : ℝ)) := by
        have hOm_pos : (0 : ℝ) < (Fintype.card (LabeledMatching (Fin n) m) : ℝ) := by
          have := nonempty_labeledMatching_of_le (Fin n) (by simpa using hmn)
          exact Nat.cast_pos.mpr Fintype.card_pos
        have hc1 := card_restrictedSpace_div hz' (by simpa using hmn)
        have hc0 := card_restrictedSpace_div hz (by simpa using hmn)
        simp only [Fintype.card_fin] at hc1 hc0
        have ht_lt : (supp z).card + 1 ≤ m := by
          have := (isMatching_and_card_le_of_isRestriction hz').2; omega
        have hpsi_rel : psi n m ((supp z).card + 1) =
            psi n m (supp z).card * (((m - (supp z).card : ℕ) : ℝ) /
              (((n - 2 * (supp z).card).choose 2 : ℕ) : ℝ)) := by
          have hstep : ∀ (a b r : ℕ),
              psi a b (r + 1) =
                psi a b r * (((b - r : ℕ) : ℝ) / (((a - 2 * r).choose 2 : ℕ) : ℝ)) := by
            intro a b r
            induction r generalizing a b with
            | zero => simp [psi_succ, psi_zero]
            | succ r ih =>
              rw [psi_succ a b (r + 1), ih (a - 2) (b - 1), psi_succ a b r, mul_assoc]
              congr 2
              rw [show b - 1 - r = b - (r + 1) by omega,
                show a - 2 - 2 * r = a - 2 * (r + 1) by omega]
          exact hstep n m (supp z).card
        have hpsi_pos : 0 < psi n m (supp z).card := psi_pos (by omega) hmn
        have hdiv : ((restrictedSpace m z').card : ℝ) / ((restrictedSpace m z).card : ℝ) =
            (((restrictedSpace m z').card : ℝ) / (Fintype.card (LabeledMatching (Fin n) m) : ℝ)) /
              (((restrictedSpace m z).card : ℝ) / (Fintype.card (LabeledMatching (Fin n) m) : ℝ))
                := by
          field_simp
        rw [hdiv, hc1, hc0, hcard', pow_succ, hpsi_rel]
        have h2ne : ((2 : ℝ)⁻¹) ^ (supp z).card ≠ 0 := by positivity
        field_simp
      -- Bound `C(n - 2t, 2) ≥ n^2 / 4` using `10 t ≤ n` and `n ≥ 6`
      have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ (((n - 2 * (supp z).card).choose 2 : ℕ) : ℝ) := by
        set k := n - 2 * (supp z).card
        have h2c : 2 * k.choose 2 = k * (k - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
        have hnat : n ^ 2 ≤ 4 * k.choose 2 := by
          have h1 : 25 * n ^ 2 ≤ 50 * (k * (k - 1)) := by
            have hk : 4 * n ≤ 5 * k := by omega
            zify [show 1 ≤ k by omega] at hk ⊢
            have hn6' : (6 : ℤ) ≤ n := by exact_mod_cast hn6
            nlinarith
          have h2 : 50 * (k * (k - 1)) = 25 * (4 * k.choose 2) := by
            calc 50 * (k * (k - 1)) = 50 * (2 * k.choose 2) := by rw [h2c]
              _ = 25 * (4 * k.choose 2) := by ring
          omega
        have hreal : (n : ℝ) ^ 2 ≤ 4 * ((k.choose 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hmt_le : ((m - (supp z).card : ℕ) : ℝ) ≤ α * (n : ℝ) :=
        (Nat.cast_le.mpr (Nat.sub_le m _)).trans hmα
      have hfac_le : 2 * (((restrictedSpace m z').card : ℝ) / ((restrictedSpace m z).card : ℝ)) ≤
          4 * α / (n : ℝ) := by
        rw [hratio_eq]
        have hnum_le : ((m - (supp z).card : ℕ) : ℝ) /
              (((n - 2 * (supp z).card).choose 2 : ℕ) : ℝ) ≤
            (α * (n : ℝ)) / ((n : ℝ) ^ 2 / 4) :=
          div_le_div₀ (by positivity) hmt_le (by positivity) hchoose_ge
        have hrhs : (α * (n : ℝ)) / ((n : ℝ) ^ 2 / 4) = 4 * α / (n : ℝ) := by
          field_simp
        linarith
      exact hratio_le.trans (mul_le_mul_of_nonneg_right hfac_le (by positivity))
    · have hempty : restrictedSpace m z' = ∅ := by
        rw [isRestriction_iff_nonempty, Finset.not_nonempty_iff_eq_empty] at hz'; exact hz'
      rw [hempty, inter_empty, card_empty, Nat.cast_zero]
      positivity
  calc ((A.filter fun y => e ∈ supp y.toFun).card : ℝ)
      ≤ (((A ∩ restrictedSpace m zPos) ∪ (A ∩ restrictedSpace m zNeg)).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsplit)
    _ ≤ ((A ∩ restrictedSpace m zPos).card : ℝ) + ((A ∩ restrictedSpace m zNeg).card : ℝ) := by
        exact_mod_cast card_union_le _ _
    _ ≤ (4 * α / (n : ℝ)) * (A.card : ℝ) + (4 * α / (n : ℝ)) * (A.card : ℝ) :=
        add_le_add (hbranch .pos (by decide)) (hbranch .neg (by decide))
    _ = (8 * α / (n : ℝ)) * (A.card : ℝ) := by ring

/-- **Lemma 2.10** (`structure_vs_randomness.tex:261-288`, `lem:low_cycle_probability`):
if `R` is a `ζ`-global rectangle with `10 |ζ| ≤ n`, `2m ≤ n`, `6 ≤ n`, and `m ≤ α n`, then
`𝒟_no(badEvent ζ R) ≤ 𝒟_no(R) * C(2|ζ|, 2) * (8 α K / n)`. -/
theorem low_cycle_probability {n m K : ℕ} {α : ℝ}
    (hn6 : 6 ≤ n) (hmn : 2 * m ≤ n) (hmα : (m : ℝ) ≤ α * (n : ℝ))
    [Nonempty (LabeledMatching (Fin n) m)]
    {ζ : Fin K → SignedGraph (Fin n)} {R : Fin K → Finset (LabeledMatching (Fin n) m)}
    (hglob : IsGlobalRect ζ R) (hrest : ∀ i, IsRestriction m (ζ i))
    (hsz : 10 * restrictionSize ζ ≤ n) :
    ((distNo n m K).toOuterMeasure (badEvent ζ R : Set _)).toReal ≤
      ((distNo n m K).toOuterMeasure (rectSet R : Set _)).toReal *
        (((2 * restrictionSize ζ).choose 2 : ℕ) : ℝ) * (8 * α * (K : ℝ) / (n : ℝ)) := by
  classical
  have hα0 : 0 ≤ α := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  have hDno_eval (S : Finset (Fin K → LabeledMatching (Fin n) m)) :
      ((distNo n m K).toOuterMeasure (S : Set _)).toReal =
        (S.card : ℝ) / ((Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ K) := by
    rw [distNo_eq, PMF.toOuterMeasure_apply_finset]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, sum_const, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_eq_mul_inv]
  rw [hDno_eval (badEvent ζ R), hDno_eval (rectSet R)]
  have hOm_pos : (0 : ℝ) < (Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ K := by
    have := Fintype.card_pos (α := LabeledMatching (Fin n) m); positivity
  suffices hcard : ((badEvent ζ R).card : ℝ) ≤
      ((rectSet R).card : ℝ) * (((2 * restrictionSize ζ).choose 2 : ℕ) : ℝ) *
        (8 * α * (K : ℝ) / (n : ℝ)) by
    calc ((badEvent ζ R).card : ℝ) / (Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ K
        ≤ (((rectSet R).card : ℝ) * (((2 * restrictionSize ζ).choose 2 : ℕ) : ℝ) *
            (8 * α * (K : ℝ) / (n : ℝ))) /
            (Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ K :=
          div_le_div_of_nonneg_right hcard hOm_pos.le
      _ = _ := by ring
  by_cases hne : ∀ i : Fin K, (R i).Nonempty
  · -- Union bound over `i : Fin K` and `e ∈ edgesWithin (activeVertices ζ)`
    have hsub_u : badEvent ζ R ⊆
        univ.biUnion fun i : Fin K =>
          (edgesWithin (activeVertices ζ)).biUnion fun e =>
            if e ∉ supp (ζ i) then
              rectSet (Function.update R i ((R i).filter fun y => e ∈ supp y.toFun))
            else ∅ := by
      intro y hy
      rcases mem_badEvent.mp hy with ⟨hyR, i, e, hey, hez, heN⟩
      refine mem_biUnion.mpr ⟨i, mem_univ i, mem_biUnion.mpr ⟨e, heN, ?_⟩⟩
      split_ifs
      rw [mem_rectSet]
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, mem_filter]
        exact ⟨(mem_rectSet.mp hyR) j, hey⟩
      · simp [Function.update_of_ne hji, (mem_rectSet.mp hyR) j]
    have hcard_upd (i : Fin K) (B : Finset (LabeledMatching (Fin n) m)) :
        ((rectSet (Function.update R i B)).card : ℝ) * ((R i).card : ℝ) =
          ((rectSet R).card : ℝ) * (B.card : ℝ) := by
      rw [card_rectSet, card_rectSet]
      have h1 := Finset.mul_prod_erase (univ : Finset (Fin K))
        (fun j => (Function.update R i B j).card) (mem_univ i)
      have h2 := Finset.mul_prod_erase (univ : Finset (Fin K)) (fun j => (R j).card) (mem_univ i)
      have hrest_eq : ∏ j ∈ univ.erase i, (Function.update R i B j).card =
          ∏ j ∈ univ.erase i, (R j).card :=
        prod_congr rfl fun j hj => by simp [Function.update_of_ne (ne_of_mem_erase hj)]
      rw [← h1, ← h2, Function.update_self, hrest_eq]
      push_cast; ring
    have hRi_pos (i : Fin K) : (0 : ℝ) < ((R i).card : ℝ) := Nat.cast_pos.mpr (hne i).card_pos
    have hterm_le (i : Fin K) (e : Edge (Fin n)) :
        ((if e ∉ supp (ζ i) then
            rectSet (Function.update R i ((R i).filter fun y => e ∈ supp y.toFun))
          else ∅).card : ℝ) ≤ (8 * α / (n : ℝ)) * ((rectSet R).card : ℝ) := by
      by_cases he : e ∉ supp (ζ i)
      · rw [ite_eq_left_iff.mpr fun h => absurd he h]
        have hsz_i : 10 * (supp (ζ i)).card ≤ n := by
          have hle : (supp (ζ i)).card ≤ restrictionSize ζ := by
            rw [restrictionSize_eq]
            exact Finset.single_le_sum (f := fun j => (supp (ζ j)).card)
              (fun _ _ => Nat.zero_le _) (mem_univ i)
          omega
        have hbd := card_filter_edge_le_of_isGlobalSet hn6 hmn hmα
          ((isGlobalRect_iff.mp hglob) i) (hrest i) hsz_i he
        have hmul := hcard_upd i ((R i).filter fun y => e ∈ supp y.toFun)
        have hmul_le :
            ((rectSet (Function.update R i
              ((R i).filter fun y => e ∈ supp y.toFun))).card : ℝ) *
              ((R i).card : ℝ) ≤
            (8 * α / (n : ℝ)) * ((rectSet R).card : ℝ) * ((R i).card : ℝ) := by
          rw [hmul]
          calc ((rectSet R).card : ℝ) * (((R i).filter fun y => e ∈ supp y.toFun).card : ℝ)
              ≤ ((rectSet R).card : ℝ) * ((8 * α / (n : ℝ)) * ((R i).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hbd (by positivity)
            _ = _ := by ring
        exact le_of_mul_le_mul_right hmul_le (hRi_pos i)
      · rw [ite_eq_right_iff.mpr fun h => absurd h he, card_empty, Nat.cast_zero]; positivity
    have hN_card : (activeVertices ζ).card ≤ 2 * restrictionSize ζ := by
      rw [activeVertices, restrictionSize_eq, Finset.mul_sum]
      calc (univ.biUnion fun i : Fin K => incidentVertices (supp (ζ i))).card
          ≤ ∑ i : Fin K, (incidentVertices (supp (ζ i))).card := card_biUnion_le
        _ = ∑ i : Fin K, 2 * (supp (ζ i)).card :=
            sum_congr rfl fun i _ =>
              card_incidentVertices (isMatching_and_card_le_of_isRestriction (hrest i)).1
    have hedges_le : ((edgesWithin (activeVertices ζ)).card : ℝ) ≤
        (((2 * restrictionSize ζ).choose 2 : ℕ) : ℝ) := by
      rw [card_edgesWithin]
      exact_mod_cast Nat.choose_le_choose 2 hN_card
    have hcard_u : (badEvent ζ R).card ≤
        ∑ i : Fin K, ∑ e ∈ edgesWithin (activeVertices ζ),
          (if e ∉ supp (ζ i) then
            rectSet (Function.update R i ((R i).filter fun y => e ∈ supp y.toFun))
          else ∅).card := by
      calc (badEvent ζ R).card
          ≤ (univ.biUnion fun i : Fin K =>
              (edgesWithin (activeVertices ζ)).biUnion fun e =>
                if e ∉ supp (ζ i) then
                  rectSet (Function.update R i ((R i).filter fun y => e ∈ supp y.toFun))
                else ∅).card := card_le_card hsub_u
        _ ≤ ∑ i : Fin K, ((edgesWithin (activeVertices ζ)).biUnion fun e =>
              if e ∉ supp (ζ i) then
                rectSet (Function.update R i ((R i).filter fun y => e ∈ supp y.toFun))
              else ∅).card := card_biUnion_le
        _ ≤ _ := sum_le_sum fun i _ => card_biUnion_le
    calc ((badEvent ζ R).card : ℝ)
        ≤ ∑ i : Fin K, ∑ e ∈ edgesWithin (activeVertices ζ),
            ((if e ∉ supp (ζ i) then
                rectSet (Function.update R i ((R i).filter fun y => e ∈ supp y.toFun))
              else ∅).card : ℝ) := by exact_mod_cast hcard_u
      _ ≤ ∑ _i : Fin K, ∑ _e ∈ edgesWithin (activeVertices ζ),
            (8 * α / (n : ℝ)) * ((rectSet R).card : ℝ) :=
          sum_le_sum fun i _ => sum_le_sum fun e _ => hterm_le i e
      _ = (K : ℝ) * ((edgesWithin (activeVertices ζ)).card : ℝ) *
            ((8 * α / (n : ℝ)) * ((rectSet R).card : ℝ)) := by
          simp [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (K : ℝ) * (((2 * restrictionSize ζ).choose 2 : ℕ) : ℝ) *
            ((8 * α / (n : ℝ)) * ((rectSet R).card : ℝ)) := by
          have hnonneg : 0 ≤ (8 * α / (n : ℝ)) * ((rectSet R).card : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hedges_le (by positivity)) hnonneg
      _ = ((rectSet R).card : ℝ) * (((2 * restrictionSize ζ).choose 2 : ℕ) : ℝ) *
            (8 * α * (K : ℝ) / (n : ℝ)) := by ring
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have hrect0 : rectSet R = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro y hy
      have hyi := (mem_rectSet.mp hy) i₀
      rw [hi₀] at hyi
      exact notMem_empty _ hyi
    have hbad0 : badEvent ζ R = ∅ := by
      rw [badEvent, hrect0, filter_empty]
    simp [hrect0, hbad0]

end LowCycleProbability

/-! ### Internal Nodes, Potential Conservation, and Claim 2.13 -/

section TreeAnalysis

/-- A node `(ζ, R)` in a `GlobalProtocol`. -/
structure GlobalNode (U : Type*) [Fintype U] [DecidableEq U] (m K : ℕ) where
  /-- Restriction tuple at the node. -/
  zeta : Fin K → SignedGraph U
  /-- Rectangle at the node. -/
  rect : Fin K → Finset (LabeledMatching U m)
  /-- Globalness of the rectangle. -/
  isGlobal : IsGlobalRect zeta rect
  /-- Nonemptiness of each coordinate. -/
  nonempty : ∀ i, (rect i).Nonempty

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Internal nodes at depth `d` of a `GlobalProtocol`. -/
def GlobalProtocol.internalNodesAt {m K : ℕ} :
    {ζ : Fin K → SignedGraph U} → {R : Fin K → Finset (LabeledMatching U m)} →
    GlobalProtocol U m K ζ R → ℕ → List (GlobalNode U m K)
  | _, _, .leaf _ _ _, _ => []
  | ζ, R, .round hglob hne _ _ _ _ _ _ _ _ _, 0 => [⟨ζ, R, hglob, hne⟩]
  | _, _, .round _ _ _ _ _ _ _ _ _ _ children, d + 1 =>
      (List.finRange _).flatMap fun j => (children j).internalNodesAt d

/-- Internal nodes at any fixed depth `d` have pairwise disjoint rectangles contained in
`rectSet R`. -/
theorem GlobalProtocol.internalNodesAt_spec {m K : ℕ}
    {ζ : Fin K → SignedGraph U} {R : Fin K → Finset (LabeledMatching U m)}
    (gp : GlobalProtocol U m K ζ R) (d : ℕ) :
    (∀ N ∈ gp.internalNodesAt d, rectSet N.rect ⊆ rectSet R) ∧
    ((gp.internalNodesAt d).Pairwise fun N₁ N₂ => Disjoint (rectSet N₁.rect) (rectSet N₂.rect))
      := by
  induction gp generalizing d with
  | leaf _ _ _ => simp [GlobalProtocol.internalNodesAt]
  | @round ζ R hglob hne speaker k subZ subA hsub hdisj hcover hpot children ih =>
    cases d with
    | zero =>
      simp only [GlobalProtocol.internalNodesAt, List.mem_singleton, List.pairwise_singleton,
        and_true]
      rintro N rfl; exact Subset.rfl
    | succ d =>
      have hsub_R (j : Fin k) : rectSet (Function.update R speaker (subA j)) ⊆ rectSet R := by
        intro y hy
        rw [mem_rectSet] at hy ⊢
        intro i
        by_cases hi : i = speaker
        · subst hi
          have := hy i; simp only [Function.update_self] at this
          rw [← hcover]; exact mem_biUnion.mpr ⟨j, mem_univ _, this⟩
        · simpa [Function.update_of_ne hi] using hy i
      have hdisj_ch (j₁ j₂ : Fin k) (hne' : j₁ ≠ j₂) :
          Disjoint (rectSet (Function.update R speaker (subA j₁)))
            (rectSet (Function.update R speaker (subA j₂))) := by
        rw [Finset.disjoint_left]
        intro y h1 h2
        have a1 : y speaker ∈ subA j₁ := by simpa using (mem_rectSet.mp h1) speaker
        have a2 : y speaker ∈ subA j₂ := by simpa using (mem_rectSet.mp h2) speaker
        exact Finset.disjoint_left.mp (hdisj hne') a1 a2
      constructor
      · intro N hN
        rcases List.mem_flatMap.mp hN with ⟨j, _, hNj⟩
        exact ((ih j d).1 N hNj).trans (hsub_R j)
      · rw [GlobalProtocol.internalNodesAt]
        have hpw : ∀ (js : List (Fin k)), js.Nodup →
            (js.flatMap fun j => (children j).internalNodesAt d).Pairwise
              (fun N₁ N₂ => Disjoint (rectSet N₁.rect) (rectSet N₂.rect)) := by
          intro js hnd
          induction js with
          | nil => simp
          | cons j₀ rest ihr =>
            rw [List.nodup_cons] at hnd
            rw [List.flatMap_cons, List.pairwise_append]
            refine ⟨(ih j₀ d).2, ihr hnd.2, fun N₁ h1 N₂ h2 => ?_⟩
            rcases List.mem_flatMap.mp h2 with ⟨j₁, hj₁, hN₂⟩
            have hne' : j₀ ≠ j₁ := fun h => hnd.1 (h ▸ hj₁)
            exact (hdisj_ch j₀ j₁ hne').mono ((ih j₀ d).1 N₁ h1) ((ih j₁ d).1 N₂ hN₂)
        exact hpw (List.finRange k) (List.nodup_finRange k)

/-- Every leaf restriction of a `GlobalProtocol` subsumes the root restriction coordinatewise. -/
private theorem GlobalProtocol.leaves_subsumes {m K : ℕ}
    {ζ : Fin K → SignedGraph U} {R : Fin K → Finset (LabeledMatching U m)}
    (gp : GlobalProtocol U m K ζ R) :
    ∀ L ∈ gp.leaves, ∀ i : Fin K, Subsumes (L.zeta i) (ζ i) := by
  induction gp with
  | leaf _ _ _ =>
    intro L hL i
    rw [GlobalProtocol.leaves_leaf] at hL
    rcases List.mem_singleton.mp hL with rfl; exact Subsumes.refl _
  | @round ζ R _ _ speaker k subZ subA hsub _ _ _ children ih =>
    intro L hL i
    rw [GlobalProtocol.leaves_round] at hL
    rcases List.mem_flatMap.mp hL with ⟨j, _, hLj⟩
    have h1 := ih j L hLj i
    by_cases hi : i = speaker
    · subst hi; simp only [Function.update_self] at h1; exact h1.trans (hsub j)
    · simpa [Function.update_of_ne hi] using h1

/-- Nonnegativity of `potential ζ R` on any nonempty `ζ`-global rectangle. -/
theorem potential_nonneg {m K : ℕ} {ζ : Fin K → SignedGraph U}
    {R : Fin K → Finset (LabeledMatching U m)}
    (hglob : IsGlobalRect ζ R) (hne : ∀ i, (R i).Nonempty) :
    0 ≤ potential ζ R := by
  rw [potential_eq]
  refine sum_nonneg fun i _ => add_nonneg (by positivity) ?_
  have hsub : R i ⊆ restrictedSpace m (ζ i) :=
    (isGlobalSet_iff.mp ((isGlobalRect_iff.mp hglob) i)).1
  have hle : ((R i).card : ℝ) ≤ ((restrictedSpace m (ζ i)).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card hsub)
  have hpos : (0 : ℝ) < ((R i).card : ℝ) := Nat.cast_pos.mpr (hne i).card_pos
  exact Real.logb_nonneg (by norm_num) ((one_le_div hpos).mpr hle)

/-- **Equation (2.3)** (`structure_vs_randomness.tex:362-383`, `eq:weighted_sum`):
the weighted average leaf potential of a `GlobalProtocol` is at most `potential ζ R +
  3 * rounds`. -/
theorem weighted_potential_le {m K : ℕ} {ζ : Fin K → SignedGraph U}
    {R : Fin K → Finset (LabeledMatching U m)} (gp : GlobalProtocol U m K ζ R) :
    (gp.leaves.map fun L =>
      (((rectSet L.rect).card : ℝ) / ((rectSet R).card : ℝ)) * potential L.zeta L.rect).sum ≤
      potential ζ R + 3 * (gp.rounds : ℝ) := by
  induction gp with
  | @leaf ζ R _ hne _ =>
    have hRpos : (0 : ℝ) < ((rectSet R).card : ℝ) := by
      rw [card_rectSet]; push_cast
      exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hne i).card_pos
    simp [GlobalProtocol.leaves_leaf, GlobalProtocol.rounds_leaf, div_self hRpos.ne']
  | @round ζ R hglob hne speaker k subZ subA hsub hdisj hcover hpot children ih =>
    have hRpos : (0 : ℝ) < ((rectSet R).card : ℝ) := by
      rw [card_rectSet]; push_cast
      exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hne i).card_pos
    have hchild_ne (j : Fin k) : ∀ i, (Function.update R speaker (subA j) i).Nonempty := by
      cases hc : children j with
      | leaf _ hne' _ => exact hne'
      | round _ hne' _ _ _ _ _ _ _ _ _ => exact hne'
    have hchild_pos (j : Fin k) :
        (0 : ℝ) < ((rectSet (Function.update R speaker (subA j))).card : ℝ) := by
      rw [card_rectSet]; push_cast
      exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hchild_ne j i).card_pos
    -- Sum of child rectangle weights equals `1`
    have hsum_w : ∑ j : Fin k,
        (((rectSet (Function.update R speaker (subA j))).card : ℝ) / ((rectSet R).card : ℝ)) =
          1 := by
      have hcard_ratio (j : Fin k) :
          ((rectSet (Function.update R speaker (subA j))).card : ℝ) / ((rectSet R).card : ℝ) =
            ((subA j).card : ℝ) / ((R speaker).card : ℝ) := by
        rw [card_rectSet, card_rectSet]
        have h1 := Finset.mul_prod_erase (univ : Finset (Fin K))
          (fun i => (Function.update R speaker (subA j) i).card) (mem_univ speaker)
        have h2 := Finset.mul_prod_erase (univ : Finset (Fin K))
          (fun i => (R i).card) (mem_univ speaker)
        have hrest_eq : ∏ i ∈ univ.erase speaker, (Function.update R speaker (subA j) i).card =
            ∏ i ∈ univ.erase speaker, (R i).card :=
          prod_congr rfl fun i hi => by simp [Function.update_of_ne (ne_of_mem_erase hi)]
        rw [← h1, ← h2, Function.update_self, hrest_eq]
        push_cast
        have hpos : (0 : ℝ) < ∏ i ∈ univ.erase speaker, ((R i).card : ℝ) :=
          Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hne i).card_pos
        exact mul_div_mul_right _ _ hpos.ne'
      simp_rw [hcard_ratio, ← Finset.sum_div]
      have hsum_c : ∑ j : Fin k, (subA j).card = (R speaker).card := by
        rw [← hcover, Finset.card_biUnion (fun a _ b _ hne' => hdisj hne')]
      have hsum_cR : ∑ j : Fin k, ((subA j).card : ℝ) = ((R speaker).card : ℝ) := by
        exact_mod_cast hsum_c
      rw [hsum_cR]
      exact div_self (Nat.cast_pos.mpr (hne speaker).card_pos).ne'
    -- Rewrite `flatMap` sum as `∑ j : Fin k`
    have hflat : ∀ (js : List (Fin k)) (g : GlobalLeaf U m K → ℝ),
        ((js.flatMap fun j => (children j).leaves).map g).sum =
          (js.map fun j => ((children j).leaves.map g).sum).sum := by
      intro js g
      induction js with
      | nil => simp
      | cons j₀ rest ihr => simp [List.flatMap_cons, List.map_append, List.sum_append, ihr]
    rw [GlobalProtocol.leaves_round, hflat]
    have hfinRange_sum (f : Fin k → ℝ) : ((List.finRange k).map f).sum = ∑ j : Fin k, f j := by
      rw [Finset.sum_eq_multiset_sum]
      have hcoe : (univ : Finset (Fin k)).val = ↑(List.finRange k) := rfl
      rw [hcoe, Multiset.map_coe, Multiset.sum_coe]
    rw [hfinRange_sum]
    -- Factor each child sum by `|R_j| / |R|`
    have hfactor (j : Fin k) :
        ((children j).leaves.map fun L =>
          (((rectSet L.rect).card : ℝ) / ((rectSet R).card : ℝ)) * potential L.zeta L.rect).sum =
        (((rectSet (Function.update R speaker (subA j))).card : ℝ) / ((rectSet R).card : ℝ)) *
          ((children j).leaves.map fun L =>
            (((rectSet L.rect).card : ℝ) /
              ((rectSet (Function.update R speaker (subA j))).card : ℝ)) *
                potential L.zeta L.rect).sum := by
      have hmul_list : ∀ (Ls : List (GlobalLeaf U m K)) (c : ℝ) (g : GlobalLeaf U m K → ℝ),
          c * (Ls.map g).sum = (Ls.map fun L => c * g L).sum := by
        intro Ls c g
        induction Ls with
        | nil => simp
        | cons a t iht => simp [mul_add, iht]
      rw [hmul_list]
      congr 1
      refine List.map_congr_left fun L _ => ?_
      have hne_j : ((rectSet (Function.update R speaker (subA j))).card : ℝ) ≠ 0 :=
        (hchild_pos j).ne'
      field_simp
    simp_rw [hfactor]
    set S := univ.sup fun j : Fin k => (children j).rounds
    have hrounds_eq : (GlobalProtocol.round hglob hne speaker k subZ subA hsub hdisj hcover hpot
        children).rounds = S + 1 := rfl
    rw [hrounds_eq]
    calc ∑ j : Fin k,
            (((rectSet (Function.update R speaker (subA j))).card : ℝ) / ((rectSet R).card : ℝ)) *
              ((children j).leaves.map fun L =>
                (((rectSet L.rect).card : ℝ) /
                  ((rectSet (Function.update R speaker (subA j))).card : ℝ)) *
                    potential L.zeta L.rect).sum
        ≤ ∑ j : Fin k,
            (((rectSet (Function.update R speaker (subA j))).card : ℝ) / ((rectSet R).card : ℝ)) *
              (potential (Function.update ζ speaker (subZ j))
                (Function.update R speaker (subA j)) + 3 * ((children j).rounds : ℝ)) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (by positivity)
      _ ≤ ∑ j : Fin k,
            (((rectSet (Function.update R speaker (subA j))).card : ℝ) / ((rectSet R).card : ℝ)) *
              (potential (Function.update ζ speaker (subZ j))
                (Function.update R speaker (subA j)) + 3 * (S : ℝ)) := by
          refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hjS : ((children j).rounds : ℝ) ≤ (S : ℝ) :=
            Nat.cast_le.mpr (Finset.le_sup (f := fun j => (children j).rounds) (mem_univ j))
          linarith
      _ = (∑ j : Fin k,
            (((rectSet (Function.update R speaker (subA j))).card : ℝ) / ((rectSet R).card : ℝ)) *
              potential (Function.update ζ speaker (subZ j))
                (Function.update R speaker (subA j))) +
          (∑ j : Fin k,
            (((rectSet (Function.update R speaker (subA j))).card : ℝ) / ((rectSet R).card : ℝ))) *
              (3 * (S : ℝ)) := by
          simp_rw [mul_add, sum_add_distrib, ← Finset.sum_mul]
      _ ≤ (potential ζ R + 3) + 1 * (3 * (S : ℝ)) := by rw [hsum_w]; linarith
      _ = potential ζ R + 3 * ((S + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Whether a restriction tuple `ζ` violates pairwise disjointness of supports or acyclicity of the
union of supports (`structure_vs_randomness.tex:322-324`). -/
def hasBadRestriction {K : ℕ} (ζ : Fin K → SignedGraph U) : Prop :=
  ¬(Pairwise fun i j => Disjoint (supp (ζ i)) (supp (ζ j))) ∨
    ¬(toSimpleGraph (univ.biUnion fun i => supp (ζ i))).IsAcyclic

theorem hasBadRestriction_iff {K : ℕ} {ζ : Fin K → SignedGraph U} :
    hasBadRestriction ζ ↔
      ¬(Pairwise fun i j => Disjoint (supp (ζ i)) (supp (ζ j))) ∨
        ¬(toSimpleGraph (univ.biUnion fun i => supp (ζ i))).IsAcyclic :=
  Iff.rfl

/-- One-step transition helper for Claim 2.13: if `ζ` is good (`¬hasBadRestriction ζ`) and a single
coordinate update `ζ' = update ζ speaker z'` becomes bad (`hasBadRestriction ζ'`), then there is an
edge `e ∈ supp z' \ supp (ζ speaker)` whose endpoints both lie in `activeVertices ζ`. -/
private theorem exists_bad_edge_of_update {K : ℕ} {ζ : Fin K → SignedGraph U}
    {speaker : Fin K} {z' : SignedGraph U}
    (hmatch : IsMatching (supp z')) (hsub : Subsumes z' (ζ speaker))
    (hgood : ¬hasBadRestriction ζ)
    (hbad : hasBadRestriction (Function.update ζ speaker z')) :
    ∃ e ∈ supp z', e ∉ supp (ζ speaker) ∧ e ∈ edgesWithin (activeVertices ζ) := by
  classical
  rw [hasBadRestriction_iff] at hgood hbad
  push Not at hgood
  rcases hgood with ⟨hdisj, hacyc⟩
  let ζ' := Function.update ζ speaker z'
  rcases hbad with hnot_disj | hnot_acyc
  · -- Case 1: two distinct coordinates share an edge `e`
    rw [Pairwise] at hnot_disj
    push Not at hnot_disj
    obtain ⟨i₁, i₂, hne, hnd⟩ := hnot_disj
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨e, he1, he2⟩ := hnd
    have hcases : (i₁ = speaker ∧ i₂ ≠ speaker) ∨ (i₂ = speaker ∧ i₁ ≠ speaker) := by
      by_cases h1 : i₁ = speaker
      · exact Or.inl ⟨h1, fun h2 => hne (h1.trans h2.symm)⟩
      · by_cases h2 : i₂ = speaker
        · exact Or.inr ⟨h2, h1⟩
        · exfalso
          simp only [Function.update_of_ne h1, Function.update_of_ne h2] at he1 he2
          exact Finset.disjoint_left.mp (hdisj hne) he1 he2
    have hget (other : Fin K) (ho : other ≠ speaker) (he_sp : e ∈ supp z')
        (he_ot : e ∈ supp (ζ other)) :
        ∃ e ∈ supp z', e ∉ supp (ζ speaker) ∧ e ∈ edgesWithin (activeVertices ζ) := by
      refine ⟨e, he_sp, fun hsp => Finset.disjoint_left.mp (hdisj ho) he_ot hsp, ?_⟩
      rw [mem_edgesWithin]
      intro u hu
      exact mem_activeVertices.mpr ⟨other, mem_incidentVertices.mpr ⟨e, he_ot, hu⟩⟩
    rcases hcases with ⟨rfl, h2⟩ | ⟨rfl, h1⟩
    · simp only [Function.update_self, Function.update_of_ne h2] at he1 he2
      exact hget i₂ h2 he1 he2
    · simp only [Function.update_self, Function.update_of_ne h1] at he1 he2
      exact hget i₁ h1 he2 he1
  · -- Case 2: `G' = toSimpleGraph (⋃_i supp (ζ' i))` contains a cycle `c`
    let E' := univ.biUnion fun i : Fin K => supp (ζ' i)
    let E₀ := univ.biUnion fun i : Fin K => supp (ζ i)
    let G' := toSimpleGraph E'
    let G₀ := toSimpleGraph E₀
    rw [SimpleGraph.IsAcyclic] at hnot_acyc
    push Not at hnot_acyc
    obtain ⟨v₀, c, hc⟩ := hnot_acyc
    -- `c` must contain an edge of `G'` not in `G₀`
    have hex_new : ∃ s ∈ c.edges, ¬(∃ h : ¬s.IsDiag, (⟨s, h⟩ : Edge U) ∈ E₀) := by
      by_contra hall
      push Not at hall
      have htrans : ∀ s ∈ c.edges, s ∈ G₀.edgeSet := by
        intro s hs
        obtain ⟨hnd, he0⟩ := hall s hs
        induction s using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeSet]
          exact ⟨hnd, he0⟩
      have hc0 : (c.transfer G₀ htrans).IsCycle :=
        (SimpleGraph.Walk.isCycle_transfer htrans).mpr hc
      exact hacyc (c.transfer G₀ htrans) hc0
    obtain ⟨s, hs_edges, hs_not0⟩ := hex_new
    have hs_G' : s ∈ G'.edgeSet := c.edges_subset_edgeSet hs_edges
    have hs_nd : ¬s.IsDiag := G'.not_isDiag_of_mem_edgeSet hs_G'
    let e : Edge U := ⟨s, hs_nd⟩
    have he_E' : e ∈ E' := by
      change (⟨s, hs_nd⟩ : Edge U) ∈ E'
      revert hs_nd hs_G'
      induction s using Sym2.ind with
      | _ u v =>
        intro hs_G' hs_nd
        rw [SimpleGraph.mem_edgeSet] at hs_G'
        exact hs_G'.2
    have he_not0 : e ∉ E₀ := fun h => hs_not0 ⟨hs_nd, h⟩
    have he_sp : e ∈ supp z' := by
      rcases mem_biUnion.mp he_E' with ⟨i, _, hi⟩
      by_cases hsp : i = speaker
      · subst hsp; simpa [ζ'] using hi
      · exfalso
        rw [show ζ' i = ζ i from Function.update_of_ne hsp z' ζ] at hi
        exact he_not0 (mem_biUnion.mpr ⟨i, mem_univ i, hi⟩)
    have he_not_sp : e ∉ supp (ζ speaker) :=
      fun h => he_not0 (mem_biUnion.mpr ⟨speaker, mem_univ speaker, h⟩)
    refine ⟨e, he_sp, he_not_sp, ?_⟩
    rw [mem_edgesWithin]
    intro w hw
    -- Rotate cycle `c` to start at `w` to get two distinct incident edges in `G'`
    have hw_supp : w ∈ c.support := c.mem_support_of_mem_edges hs_edges hw
    let c' := c.rotate w hw_supp
    have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hw_supp).mpr hc
    cases hce : c' with
    | nil => exact absurd hce hc'.ne_nil
    | @cons _ u _ hadj₁ p =>
      have hnodup := hc'.edges_nodup
      rw [hce, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
      have hnot_mem : s(w, u) ∉ p.edges := hnodup.1
      cases hrev : p.reverse with
      | nil => exact (G'.ne_of_adj hadj₁ rfl).elim
      | @cons _ v _ hadj₂ q =>
        have hmem_v : s(w, v) ∈ p.edges := by
          have h1 : s(w, v) ∈ p.reverse.edges := by rw [hrev]; simp
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h1
          exact h1
        have hne_sv : s(w, u) ≠ s(w, v) := fun h => hnot_mem (h ▸ hmem_v)
        let e₁ : Edge U := ⟨s(w, u), Sym2.mk_isDiag_iff.not.mpr (G'.ne_of_adj hadj₁)⟩
        let e₂ : Edge U := ⟨s(w, v), Sym2.mk_isDiag_iff.not.mpr (G'.ne_of_adj hadj₂)⟩
        have he₁_E' : e₁ ∈ E' := hadj₁.2
        have he₂_E' : e₂ ∈ E' := hadj₂.2
        have hex_other : ∃ e' ∈ E', e' ≠ e ∧ w ∈ e'.1 := by
          by_cases h1 : e₁ = e
          · refine ⟨e₂, he₂_E', ?_, Sym2.mem_mk_left w v⟩
            intro h2
            exact hne_sv (congrArg Subtype.val (h1.trans h2.symm))
          · exact ⟨e₁, he₁_E', h1, Sym2.mem_mk_left w u⟩
        obtain ⟨e', he'_E', he'_ne, hw_e'⟩ := hex_other
        rcases mem_biUnion.mp he'_E' with ⟨j, _, hj⟩
        have hj_ne : j ≠ speaker := by
          intro hjsp; subst hjsp
          simp only [ζ', Function.update_self] at hj
          exact hmatch e' hj e he_sp he'_ne w hw_e' hw
        rw [show ζ' j = ζ j from Function.update_of_ne hj_ne z' ζ] at hj
        exact mem_activeVertices.mpr ⟨j, mem_incidentVertices.mpr ⟨e', hj, hw_e'⟩⟩

/-- **Claim 2.13** (`structure_vs_randomness.tex:411-454`, `claim:cycle`):
for every leaf `L` of a `GlobalProtocol` starting from a good restriction `ζ` such that
`hasBadRestriction L.zeta`, there is a depth `d < gp.rounds` and an internal node
`N ∈ gp.internalNodesAt d` with `|N.zeta| ≤
  |L.zeta|` and `rectSet L.rect ⊆ badEvent N.zeta N.rect`. -/
theorem cycle_ancestor_bad_event {m K : ℕ} {ζ : Fin K → SignedGraph U}
    {R : Fin K → Finset (LabeledMatching U m)} (gp : GlobalProtocol U m K ζ R)
    (hroot : ¬hasBadRestriction ζ)
    (L : GlobalLeaf U m K) (hL : L ∈ gp.leaves) (hbad : hasBadRestriction L.zeta) :
    ∃ d < gp.rounds, ∃ N ∈ gp.internalNodesAt d,
      restrictionSize N.zeta ≤ restrictionSize L.zeta ∧
        rectSet L.rect ⊆ badEvent N.zeta N.rect := by
  induction gp with
  | leaf _ _ _ =>
    rw [GlobalProtocol.leaves_leaf] at hL
    rcases List.mem_singleton.mp hL with rfl
    exact absurd hbad hroot
  | @round ζ R hglob hne speaker k subZ subA hsub hdisj hcover hpot children ih =>
    rw [GlobalProtocol.leaves_round] at hL
    rcases List.mem_flatMap.mp hL with ⟨j, _, hLj⟩
    let ζ' := Function.update ζ speaker (subZ j)
    let R' := Function.update R speaker (subA j)
    by_cases hbad' : hasBadRestriction ζ'
    · -- Badness appeared at this very round: pick the root node `N = ⟨ζ, R, hglob, hne⟩` at `d = 0`
      have hchild_glob : IsGlobalRect ζ' R' := by
        cases hc : children j with
        | leaf hg _ _ => exact hg
        | round hg _ _ _ _ _ _ _ _ _ _ => exact hg
      have hchild_ne : ∀ i, (R' i).Nonempty := by
        cases hc : children j with
        | leaf _ hn _ => exact hn
        | round _ hn _ _ _ _ _ _ _ _ _ => exact hn
      have hz'_rest : IsRestriction m (subZ j) := by
        have h := isRestriction_of_isGlobalRect_nonempty hchild_glob hchild_ne speaker
        simpa [ζ'] using h
      obtain ⟨e, he_sp, he_not_sp, he_within⟩ :=
        exists_bad_edge_of_update (isMatching_and_card_le_of_isRestriction hz'_rest).1
          (hsub j) hroot hbad'
      refine ⟨0, by simp [GlobalProtocol.rounds_round], ⟨ζ, R, hglob, hne⟩,
        by simp [GlobalProtocol.internalNodesAt], ?_, ?_⟩
      · rw [restrictionSize_eq, restrictionSize_eq]
        refine sum_le_sum fun i _ => card_le_card ?_
        have hsub_L : Subsumes (L.zeta i) (ζ i) := by
          have h1 := (children j).leaves_subsumes L hLj i
          by_cases hi : i = speaker
          · subst hi; simp only [Function.update_self] at h1; exact h1.trans (hsub j)
          · simpa [Function.update_of_ne hi] using h1
        exact hsub_L.supp_subset
      · intro y hyL
        have hyR' : y ∈ rectSet R' := (children j).leaves_spec.2.1 L hLj hyL
        have hyR : y ∈ rectSet R := by
          rw [mem_rectSet] at hyR' ⊢
          intro i
          by_cases hi : i = speaker
          · subst hi
            have := hyR' i; simp only [R', Function.update_self] at this
            rw [← hcover]; exact mem_biUnion.mpr ⟨j, mem_univ _, this⟩
          · simpa [R', Function.update_of_ne hi] using hyR' i
        have hy_sp : y speaker ∈ subA j := by simpa [R'] using (mem_rectSet.mp hyR') speaker
        have hy_rest : y speaker ∈ restrictedSpace m (subZ j) := by
          have h := (isGlobalSet_iff.mp ((isGlobalRect_iff.mp hchild_glob) speaker)).1
          simp only [ζ', R', Function.update_self] at h
          exact h hy_sp
        have he_y : e ∈ supp (y speaker).toFun :=
          (mem_restrictedSpace.mp hy_rest).supp_subset he_sp
        exact mem_badEvent.mpr ⟨hyR, speaker, e, he_y, he_not_sp, he_within⟩
    · -- Still good at child `j`: recurse into `children j`
      obtain ⟨d, hd, N, hN, hsz, hsub_bad⟩ := ih j hbad' hLj
      have hd' : d + 1 < (GlobalProtocol.round hglob hne speaker k subZ subA hsub hdisj hcover
          hpot children).rounds := by
        simp only [GlobalProtocol.rounds_round]
        have hle : (children j).rounds ≤ univ.sup fun j' : Fin k => (children j').rounds :=
          Finset.le_sup (f := fun j' => (children j').rounds) (mem_univ j)
        omega
      refine ⟨d + 1, hd', N, ?_, hsz, hsub_bad⟩
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hN⟩

end TreeAnalysis

end Papers.arxiv_2503_23404
