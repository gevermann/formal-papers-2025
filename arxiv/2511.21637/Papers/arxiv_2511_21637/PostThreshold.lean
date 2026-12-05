module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Arctic Auctions, Linear
   Fisher Markets, and Rational Convex Programs", arXiv:2511.21637,
   https://arxiv.org/abs/2511.21637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21637.Scaling
public import Papers.arxiv_2511_21637.RCP
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Post-Threshold Exact Lexicographic Termination (Section 5)

Proves that once an Algorithm 1 state `st` on a non-degenerate integer-input Arctic Auction
(`uNat i j ≤ U`, `1 ≤ U`) satisfies `∑ (p*_j - st.p_j) < closeThreshold m U` where
`closeThreshold m U = 1 / (U * (m * U^(m - 1))²)`, every `PhaseStep` strictly decreases the
bounded lexicographic measure
`lexMeasure st p* = (m - |G_eq(st)|) * (n + 1) + |st.active \ tightBuyers st| < (m + 1) * (n + 1)`.
Consequently, Algorithm 1 terminates exactly at zero potential (`Φ = 0`) in at most
`lexMeasure st p* < (m + 1) * (n + 1)` additional phases (`exists_post_threshold_tail`).

## Main results

* `Papers.«arxiv-2511.21637».closeThreshold`
* `Papers.«arxiv-2511.21637».lexMeasure`
* `Papers.«arxiv-2511.21637».post_threshold_lex_decrease`
* `Papers.«arxiv-2511.21637».exists_post_threshold_tail`
-/

public section

namespace Papers.arxiv_2511_21637

open Cslib.GameTheory.Market Cslib.WeightedCut Finset

section PostThreshold

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Threshold `ε = 1 / (U * (m * U^(m - 1))²)` below which the price vector `st.p` locks onto
the equilibrium mbpb subgraph `E(p*)`. -/
noncomputable def closeThreshold (m U : ℕ) : ℝ :=
  1 / ((U : ℝ) * ((m : ℝ) * (U : ℝ) ^ (m - 1)) ^ 2)

theorem closeThreshold_eq (m U : ℕ) :
    closeThreshold m U = 1 / ((U : ℝ) * ((m : ℝ) * (U : ℝ) ^ (m - 1)) ^ 2) := by rfl

theorem closeThreshold_pos {m U : ℕ} (hm : 1 ≤ m) (hU : 1 ≤ U) :
    0 < closeThreshold m U := by
  dsimp only [closeThreshold]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU
  positivity

/-- Set of goods whose current price already equals the equilibrium price `p*`. -/
noncomputable def eqGoods {M : ArcticAuction B G} (st : AlgState M) (pStar : G → ℝ) : Finset G :=
  @Finset.filter G (fun j : G => st.p j = pStar j) (Classical.decPred _) Finset.univ

/-- Set of buyers belonging to the neighborhood of some tight set of goods in `st`. -/
noncomputable def tightBuyers {M : ArcticAuction B G} (st : AlgState M) : Finset B :=
  @Finset.filter B
    (fun i : B => ∃ S : Finset G, IsTightSet st.p st.capB st.edge S ∧ i ∈ neighborG st.edge S)
    (Classical.decPred _) Finset.univ

/-- Lexicographic termination measure `(m - |G_eq(st)|) * (n + 1) + |st.active \ tightBuyers st|`,
which strictly decreases at every `PhaseStep` once `∑ (p*_j - st.p_j) < closeThreshold m U`. -/
noncomputable def lexMeasure [DecidableEq B] {M : ArcticAuction B G}
    (st : AlgState M) (pStar : G → ℝ) : ℕ :=
  (Fintype.card G - (eqGoods st pStar).card) * (Fintype.card B + 1) +
    (st.active \ tightBuyers st).card

theorem lexMeasure_lt [DecidableEq B] {M : ArcticAuction B G}
    (st : AlgState M) (pStar : G → ℝ) :
    lexMeasure st pStar < (Fintype.card G + 1) * (Fintype.card B + 1) := by
  dsimp only [lexMeasure]
  have h1 : Fintype.card G - (eqGoods st pStar).card ≤ Fintype.card G := Nat.sub_le _ _
  have h2 : (st.active \ tightBuyers st).card ≤ Fintype.card B := Finset.card_le_univ _
  have h3 : (Fintype.card G - (eqGoods st pStar).card) * (Fintype.card B + 1) ≤
      Fintype.card G * (Fintype.card B + 1) := Nat.mul_le_mul_right _ h1
  nlinarith

private theorem IterChain.eq_of_zero [DecidableEq G] {M : ArcticAuction B G}
    {st₀ st₁ : AlgState M} {f₀ f₁ : G → B → ℝ} {I₀ I₁ : Finset B}
    (hchain : IterChain 0 st₀ f₀ I₀ st₁ f₁ I₁) :
    st₀ = st₁ ∧ f₀ = f₁ ∧ I₀ = I₁ := by
  cases hchain; exact ⟨rfl, rfl, rfl⟩

/-- Helper: prices are monotone along any `IterChain`. -/
private theorem IterChain.price_mono [DecidableEq G] {M : ArcticAuction B G} {k : ℕ}
    {st₀ st₁ : AlgState M} {f₀ f₁ : G → B → ℝ} {I₀ I₁ : Finset B}
    (hchain : IterChain k st₀ f₀ I₀ st₁ f₁ I₁) (j : G) :
    st₀.p j ≤ st₁.p j := by
  induction hchain with
  | nil _ _ _ => exact le_rfl
  | @snoc _ _ stA _ _ _ _ _ _ _ _ hiter ih =>
    refine ih.trans ?_
    rw [hiter.price_eq]; dsimp only
    split_ifs; exacts [by nlinarith [hiter.theta_gt_one, stA.price_pos j], le_rfl]

/-- Helper: if an `IterChain` has length `k ≥ 1`, every good in `neighborB st₀.edge I₀` strictly
increases in price. -/
private theorem IterChain.first_strict [DecidableEq G] {M : ArcticAuction B G} {k : ℕ}
    {st₀ st₁ : AlgState M} {f₀ f₁ : G → B → ℝ} {I₀ I₁ : Finset B}
    (hchain : IterChain k st₀ f₀ I₀ st₁ f₁ I₁) :
    0 < k → ∀ {j : G}, j ∈ neighborB st₀.edge I₀ → st₀.p j < st₁.p j := by
  induction hchain with
  | nil _ _ _ => intro hk; omega
  | @snoc k' stA stB _ _ _ _ IA _ _ ch hiter ih =>
    intro _ j hj
    rcases Nat.eq_zero_or_pos k' with rfl | hk'
    · obtain ⟨rfl, _, rfl⟩ := ch.eq_of_zero
      rw [hiter.price_eq]; dsimp only; rw [ite_eq_left hj]
      nlinarith [hiter.theta_gt_one, stA.price_pos j]
    · refine (ih hk' hj).trans_le ?_
      rw [hiter.price_eq]; dsimp only
      split_ifs; exacts [by nlinarith [hiter.theta_gt_one, stB.price_pos j], le_rfl]

/-- Close-to-equilibrium Property (i): if `∑ (p*_j - st.p_j) < closeThreshold m U`, then every
mbpb edge at `st.p` is also an mbpb edge at `p*`. -/
private theorem mbpb_subset_of_close {M : ArcticAuction B G} (hnd : M.IsNonDegenerate)
    {mNat : B → ℕ} {uNat : B → G → ℕ} {U : ℕ} (hU : 1 ≤ U)
    (hm : ∀ i : B, M.budget i = (mNat i : ℝ))
    (hu : ∀ i : B, ∀ j : G, M.utility i j = (uNat i j : ℝ))
    (huU : ∀ i : B, ∀ j : G, uNat i j ≤ U)
    {xStar : B → G → ℝ} {sStar : B → ℝ} {pStar : G → ℝ}
    (heq : M.IsEquilibrium xStar sStar pStar) (st : AlgState M)
    (hclose : ∑ j : G, (pStar j - st.p j) < closeThreshold (Fintype.card G) U)
    (i : B) (j : G) (hmj : M.IsMbpbGood st.p i j) :
    M.IsMbpbGood pStar i j := by
  rw [ArcticAuction.isMbpbGood_iff_forall_le]
  intro k
  by_contra hlt
  push Not at hlt
  rw [M.bangPerBuck_eq, M.bangPerBuck_eq] at hlt
  have hcross_pos : 0 < M.utility i k * pStar j - M.utility i j * pStar k := by
    have h1 := (div_lt_div_iff₀ (heq.price_pos j) (heq.price_pos k)).mp hlt
    linarith
  have huk_pos : 0 < uNat i k := by
    by_contra h0
    have hz : uNat i k = 0 := by omega
    have hu0 : M.utility i k = 0 := by rw [hu i k, hz, Nat.cast_zero]
    have hnn : 0 ≤ M.utility i j * pStar k :=
      mul_nonneg (M.utility_nonneg i j) (heq.price_pos k).le
    rw [hu0, zero_mul, zero_sub] at hcross_pos
    linarith
  obtain ⟨numJ, denJ, _, hdenJ_pos, hdenJ_le, hpJ⟩ :=
    exists_int_equilibrium_price_denom hnd hU hm hu huU heq j
  obtain ⟨numK, denK, _, hdenK_pos, hdenK_le, hpK⟩ :=
    exists_int_equilibrium_price_denom hnd hU hm hu huU heq k
  set Qmax : ℝ := (Fintype.card G : ℝ) * (U : ℝ) ^ (Fintype.card G - 1)
  have hQmax_pos : 0 < Qmax := by
    have hm1 : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨j⟩
    have hm_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr hm1
    have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU
    positivity
  have hdenJ_leR : (denJ : ℝ) ≤ Qmax := by dsimp only [Qmax]; exact_mod_cast hdenJ_le
  have hdenK_leR : (denK : ℝ) ≤ Qmax := by dsimp only [Qmax]; exact_mod_cast hdenK_le
  have hcross_ge : 1 / Qmax ^ 2 ≤ M.utility i k * pStar j - M.utility i j * pStar k := by
    have hmul_eq : (M.utility i k * pStar j - M.utility i j * pStar k) * ((denJ : ℝ) * (denK : ℝ)) =
        ((uNat i k * numJ * denK : ℕ) : ℝ) - ((uNat i j * numK * denJ : ℕ) : ℝ) := by
      rw [hu i k, hu i j, hpJ, hpK]
      have hdJ : (denJ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdenJ_pos.ne'
      have hdK : (denK : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdenK_pos.ne'
      push_cast; field_simp [hdJ, hdK]
    have hdiff_pos : (0 : ℝ) <
        ((uNat i k * numJ * denK : ℕ) : ℝ) - ((uNat i j * numK * denJ : ℕ) : ℝ) := by
      rw [← hmul_eq]
      exact mul_pos hcross_pos (mul_pos (Nat.cast_pos.mpr hdenJ_pos) (Nat.cast_pos.mpr hdenK_pos))
    have hnat_lt : uNat i j * numK * denJ < uNat i k * numJ * denK := by
      exact_mod_cast (sub_pos.mp hdiff_pos)
    have hdiff_ge1 : (1 : ℝ) ≤
        ((uNat i k * numJ * denK : ℕ) : ℝ) - ((uNat i j * numK * denJ : ℕ) : ℝ) := by
      have h1 : uNat i j * numK * denJ + 1 ≤ uNat i k * numJ * denK := hnat_lt
      have h2 : ((uNat i j * numK * denJ : ℕ) : ℝ) + 1 ≤ ((uNat i k * numJ * denK : ℕ) : ℝ) := by
        exact_mod_cast h1
      linarith
    have hprod_le : (denJ : ℝ) * (denK : ℝ) ≤ Qmax ^ 2 := by nlinarith
    have hprod_pos : (0 : ℝ) < (denJ : ℝ) * (denK : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hdenJ_pos) (Nat.cast_pos.mpr hdenK_pos)
    calc 1 / Qmax ^ 2 ≤ 1 / ((denJ : ℝ) * (denK : ℝ)) :=
          one_div_le_one_div_of_le hprod_pos hprod_le
      _ ≤ M.utility i k * pStar j - M.utility i j * pStar k := by
          rw [div_le_iff₀ hprod_pos]; linarith
  have hgap_j : pStar j - st.p j < closeThreshold (Fintype.card G) U :=
    lt_of_le_of_lt
      (Finset.single_le_sum (f := fun g => pStar g - st.p g)
        (fun g _ => by linarith [st.price_le_equilibrium hnd heq g]) (Finset.mem_univ j)) hclose
  have huk_leU : M.utility i k ≤ (U : ℝ) := by rw [hu i k]; exact_mod_cast huU i k
  have huk_Rpos : 0 < M.utility i k := by rw [hu i k]; exact Nat.cast_pos.mpr huk_pos
  have hprod_lt : M.utility i k * (pStar j - st.p j) < 1 / Qmax ^ 2 := by
    have h1 : M.utility i k * (pStar j - st.p j) <
        M.utility i k * closeThreshold (Fintype.card G) U :=
      mul_lt_mul_of_pos_left hgap_j huk_Rpos
    have h2 : M.utility i k * closeThreshold (Fintype.card G) U ≤
        (U : ℝ) * closeThreshold (Fintype.card G) U :=
      mul_le_mul_of_nonneg_right huk_leU (closeThreshold_pos (Fintype.card_pos_iff.mpr ⟨j⟩) hU).le
    have h3 : (U : ℝ) * closeThreshold (Fintype.card G) U = 1 / Qmax ^ 2 := by
      dsimp only [closeThreshold, Qmax]
      have hU_ne : (U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hU_ne]
    linarith
  have hpk_le : st.p k ≤ pStar k := st.price_le_equilibrium hnd heq k
  have hcross_st : M.utility i j * st.p k < M.utility i k * st.p j := by
    have h1 : M.utility i j * st.p k ≤ M.utility i j * pStar k :=
      mul_le_mul_of_nonneg_left hpk_le (M.utility_nonneg i j)
    linarith
  have hst_ge := (ArcticAuction.isMbpbGood_iff_forall_le M st.p i j).mp hmj k
  rw [M.bangPerBuck_eq, M.bangPerBuck_eq, div_le_div_iff₀ (st.price_pos k) (st.price_pos j)]
    at hst_ge
  linarith

/-- Close-to-equilibrium Property (ii): if `∑ (p*_j - st.p_j) < closeThreshold m U`,
`M.mbpb st.p i = 1`, and `M.IsMbpbGood st.p i j`, then `st.p j = pStar j`. -/
private theorem mbpb_eq_one_imp_price_eq {M : ArcticAuction B G} (hnd : M.IsNonDegenerate)
    {mNat : B → ℕ} {uNat : B → G → ℕ} {U : ℕ} (hU : 1 ≤ U)
    (hm : ∀ i : B, M.budget i = (mNat i : ℝ))
    (hu : ∀ i : B, ∀ j : G, M.utility i j = (uNat i j : ℝ))
    (huU : ∀ i : B, ∀ j : G, uNat i j ≤ U)
    {xStar : B → G → ℝ} {sStar : B → ℝ} {pStar : G → ℝ}
    (heq : M.IsEquilibrium xStar sStar pStar) (st : AlgState M)
    (hclose : ∑ j : G, (pStar j - st.p j) < closeThreshold (Fintype.card G) U)
    {i : B} {j : G} (hα1 : M.mbpb st.p i = 1) (hmj : M.IsMbpbGood st.p i j) :
    st.p j = pStar j := by
  have hu_eq_p : M.utility i j = st.p j := by
    rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq, hα1, div_eq_one_iff_eq (st.price_pos j).ne']
      at hmj
    exact hmj
  have hle : st.p j ≤ pStar j := st.price_le_equilibrium hnd heq j
  by_contra hne
  have hlt : st.p j < pStar j := lt_of_le_of_ne hle hne
  obtain ⟨numJ, denJ, _, hdenJ_pos, hdenJ_le, hpJ⟩ :=
    exists_int_equilibrium_price_denom hnd hU hm hu huU heq j
  have hnat_lt : uNat i j * denJ < numJ := by
    have h1 : (uNat i j : ℝ) * (denJ : ℝ) < (numJ : ℝ) := by
      have h2 : (uNat i j : ℝ) < (numJ : ℝ) / (denJ : ℝ) := by
        rw [← hu i j, ← hpJ, hu_eq_p]; exact hlt
      exact (lt_div_iff₀ (Nat.cast_pos.mpr hdenJ_pos)).mp h2
    exact_mod_cast h1
  have hdiff_ge : 1 / (denJ : ℝ) ≤ pStar j - st.p j := by
    rw [← hu_eq_p, hu i j, hpJ, div_le_iff₀ (Nat.cast_pos.mpr hdenJ_pos)]
    have h1 : ((uNat i j * denJ : ℕ) : ℝ) + 1 ≤ (numJ : ℝ) := by exact_mod_cast hnat_lt
    have hdJ : (denJ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdenJ_pos.ne'
    have h2 : ((numJ : ℝ) / (denJ : ℝ) - (uNat i j : ℝ)) * (denJ : ℝ) =
        (numJ : ℝ) - ((uNat i j * denJ : ℕ) : ℝ) := by push_cast; field_simp [hdJ]
    linarith
  have hm1 : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨j⟩
  set Qmax : ℝ := (Fintype.card G : ℝ) * (U : ℝ) ^ (Fintype.card G - 1)
  have hQmax_ge1 : 1 ≤ Qmax := by
    have h1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.one_le_cast.mpr hm1
    have h2 : (1 : ℝ) ≤ (U : ℝ) ^ (Fintype.card G - 1) :=
      one_le_pow₀ (Nat.one_le_cast.mpr hU)
    dsimp only [Qmax]; nlinarith
  have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := Nat.one_le_cast.mpr hU
  have hden_le : (denJ : ℝ) ≤ (U : ℝ) * Qmax ^ 2 := by
    have h1 : (denJ : ℝ) ≤ Qmax := by dsimp only [Qmax]; exact_mod_cast hdenJ_le
    nlinarith
  have hε_le : closeThreshold (Fintype.card G) U ≤ 1 / (denJ : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hdenJ_pos) hden_le
  have hgap_j : pStar j - st.p j < closeThreshold (Fintype.card G) U :=
    lt_of_le_of_lt
      (Finset.single_le_sum (f := fun g => pStar g - st.p g)
        (fun g _ => by linarith [st.price_le_equilibrium hnd heq g]) (Finset.mem_univ j)) hclose
  linarith

/-- Helper: when every active mbpb edge of `st` is also an mbpb edge at `p*`, the ratio
`nodeRatio (.inl j) = st.p j / p* j`, `nodeRatio (.inr i) = mbpb p* i / mbpb st.p i` is
invariant along every path in the residual network `BipResAdj st.edge f`. -/
private theorem nodeRatio_eq_of_resPath {M : ArcticAuction B G}
    {pStar : G → ℝ} (hpStar : ∀ j, 0 < pStar j)
    (st : AlgState M) {f : G → B → ℝ} (hf : IsFeasibleBipFlow st.p st.capB st.edge f)
    (hsub : ∀ i j, M.IsMbpbGood st.p i j → M.IsMbpbGood pStar i j)
    {u v : G ⊕ B} (hpath : Relation.ReflTransGen (BipResAdj st.edge f) u v) :
    Sum.elim (fun j => st.p j / pStar j) (fun i => M.mbpb pStar i / M.mbpb st.p i) u =
      Sum.elim (fun j => st.p j / pStar j) (fun i => M.mbpb pStar i / M.mbpb st.p i) v := by
  have hedge : ∀ i j, st.edge i j → st.p j / pStar j = M.mbpb pStar i / M.mbpb st.p i := by
    intro i j ⟨hi_act, hmj⟩
    have hmjStar := hsub i j hmj
    rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq] at hmj hmjStar
    have hα_pos : 0 < M.mbpb st.p i :=
      lt_of_lt_of_le one_pos (st.active_mbpb_ge_one i hi_act)
    have hu_eq1 : M.utility i j = M.mbpb st.p i * st.p j :=
      (div_eq_iff (st.price_pos j).ne').mp hmj
    have hu_eq2 : M.utility i j = M.mbpb pStar i * pStar j :=
      (div_eq_iff (hpStar j).ne').mp hmjStar
    rw [div_eq_div_iff (hpStar j).ne' hα_pos.ne']
    linarith
  induction hpath with
  | refl => rfl
  | @tail b c _ hbc ih =>
    rw [ih]
    cases b with
    | inl j =>
      cases c with
      | inl _ => exact False.elim hbc
      | inr i => exact hedge i j hbc
    | inr i =>
      cases c with
      | inl j =>
        have hpos : 0 < f j i := hbc
        have hE : st.edge i j := by by_contra hnot; linarith [hf.2.1 j i hnot]
        exact (hedge i j hE).symm
      | inr _ => exact False.elim hbc

/-- Helper: along an `IterChain` within the `closeThreshold` neighborhood, if no good reaches
`p*`, then `neighborB st₁.edge I₁` stays disjoint from `eqGoods`. -/
private theorem IterChain.lt_price_of_no_new_eq [DecidableEq G] {M : ArcticAuction B G}
    (hnd : M.IsNonDegenerate) {mNat : B → ℕ} {uNat : B → G → ℕ} {U : ℕ} (hU : 1 ≤ U)
    (hm : ∀ i : B, M.budget i = (mNat i : ℝ))
    (hu : ∀ i : B, ∀ j : G, M.utility i j = (uNat i j : ℝ))
    (huU : ∀ i : B, ∀ j : G, uNat i j ≤ U)
    {xStar : B → G → ℝ} {sStar : B → ℝ} {pStar : G → ℝ}
    (heq : M.IsEquilibrium xStar sStar pStar)
    {k : ℕ} {st₀ st₁ : AlgState M} {f₀ f₁ : G → B → ℝ} {I₀ I₁ : Finset B}
    (hchain : IterChain k st₀ f₀ I₀ st₁ f₁ I₁) :
    ∑ j : G, (pStar j - st₀.p j) < closeThreshold (Fintype.card G) U →
    (∀ j : G, st₁.p j = pStar j → st₀.p j = pStar j) →
    (∀ j ∈ neighborB st₀.edge I₀, st₀.p j < pStar j) →
    ∀ j ∈ neighborB st₁.edge I₁, st₁.p j < pStar j := by
  induction hchain with
  | nil _ _ _ => intro _ _ hJ₀; exact hJ₀
  | @snoc k' st0 stA stB _ _ fB I0 IA IB ch hiter ih =>
    intro hclose hno_new hJ₀_lt
    have hp_0A : ∀ j : G, st0.p j ≤ stA.p j := ch.price_mono
    have hp_AB : ∀ j : G, stA.p j ≤ stB.p j := fun j => by
      rw [hiter.price_eq]; dsimp only
      split_ifs; exacts [by nlinarith [hiter.theta_gt_one, stA.price_pos j], le_rfl]
    have hno_newA : ∀ j : G, stA.p j = pStar j → st0.p j = pStar j := fun j hj =>
      hno_new j (le_antisymm (stB.price_le_equilibrium hnd heq j) (hj ▸ hp_AB j))
    have hJA_lt : ∀ j ∈ neighborB stA.edge IA, stA.p j < pStar j := ih hclose hno_newA hJ₀_lt
    have hcloseB : ∑ j : G, (pStar j - stB.p j) < closeThreshold (Fintype.card G) U := by
      refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ => ?_) hclose
      linarith [hp_0A j, hp_AB j]
    have hsubB : ∀ i j, M.IsMbpbGood stB.p i j → M.IsMbpbGood pStar i j :=
      mbpb_subset_of_close hnd hU hm hu huU heq stB hcloseB
    intro g hg
    obtain ⟨b, hbIB, hEbg⟩ := mem_neighborB.mp hg
    obtain ⟨i, hiIA, hpath⟩ := hiter.I'_reach b hbIB
    have hGne : Nonempty G := ⟨g⟩
    have hi_actA : i ∈ stA.active := hiter.active_sub (hiter.I_sub_active' hiIA)
    obtain ⟨j, hj_mbpbA⟩ := @ArcticAuction.exists_mbpb_good _ _ _ hGne M stA.p i
    have hEijA : stA.edge i j := ⟨hi_actA, hj_mbpbA⟩
    have hjJA : j ∈ neighborB stA.edge IA := mem_neighborB.mpr ⟨i, hiIA, hEijA⟩
    have hEijB : stB.edge i j := ⟨hiter.I_sub_active' hiIA, hiter.I_edge_keep i hiIA j hEijA⟩
    have hstep1 : BipResAdj stB.edge fB (.inl g) (.inr b) := hEbg
    have hstep2 : BipResAdj stB.edge fB (.inl j) (.inr i) := hEijB
    have hr1 := nodeRatio_eq_of_resPath heq.price_pos stB hiter.f'_bal.1 hsubB
      (Relation.ReflTransGen.head hstep1 hpath)
    have hr2 := nodeRatio_eq_of_resPath heq.price_pos stB hiter.f'_bal.1 hsubB
      (Relation.ReflTransGen.single hstep2)
    have hratio : stB.p g / pStar g = stB.p j / pStar j := by
      simpa using hr1.trans hr2.symm
    have hpBj_lt : stB.p j < pStar j := by
      refine lt_of_le_of_ne (stB.price_le_equilibrium hnd heq j) fun heqB => ?_
      have h0eq : st0.p j = pStar j := hno_new j heqB
      have hAeq : stA.p j = pStar j :=
        le_antisymm (stA.price_le_equilibrium hnd heq j) (h0eq ▸ hp_0A j)
      linarith [hJA_lt j hjJA]
    have hrat_lt1 : stB.p j / pStar j < 1 := (div_lt_one (heq.price_pos j)).mpr hpBj_lt
    rw [← hratio, div_lt_one (heq.price_pos g)] at hrat_lt1
    exact hrat_lt1

/-- **Post-threshold lexicographic termination lemma**: for an integer-input non-degenerate Arctic
Auction (`uNat i j ≤ U`, `1 ≤ U`), whenever `∑ (p*_j - st₀.p_j) < closeThreshold m U`, every
`PhaseStep` strictly decreases `lexMeasure stEnd pStar < lexMeasure st₀ pStar`. -/
theorem post_threshold_lex_decrease [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G}
    (hnd : M.IsNonDegenerate) {mNat : B → ℕ} {uNat : B → G → ℕ} {U : ℕ} (hU : 1 ≤ U)
    (hm : ∀ i : B, M.budget i = (mNat i : ℝ))
    (hu : ∀ i : B, ∀ j : G, M.utility i j = (uNat i j : ℝ))
    (huU : ∀ i : B, ∀ j : G, uNat i j ≤ U)
    {xStar : B → G → ℝ} {sStar : B → ℝ} {pStar : G → ℝ}
    (heq : M.IsEquilibrium xStar sStar pStar)
    {st₀ stEnd : AlgState M} {f₀ fEnd : G → B → ℝ} {kind : PhaseType}
    (hstep : PhaseStep st₀ stEnd f₀ fEnd kind)
    (hclose : ∑ j : G, (pStar j - st₀.p j) < closeThreshold (Fintype.card G) U) :
    lexMeasure stEnd pStar < lexMeasure st₀ pStar := by
  classical
  have hGeq_sub : eqGoods st₀ pStar ⊆ eqGoods stEnd pStar := by
    intro j hj
    simp only [eqGoods, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact le_antisymm (stEnd.price_le_equilibrium hnd heq j) (hj ▸ hstep.price_mono j)
  by_cases hGeq_lt : (eqGoods st₀ pStar).card < (eqGoods stEnd pStar).card
  · dsimp only [lexMeasure]
    have hcard_le : (eqGoods stEnd pStar).card ≤ Fintype.card G := Finset.card_le_univ _
    have h1 : Fintype.card G - (eqGoods stEnd pStar).card + 1 ≤
        Fintype.card G - (eqGoods st₀ pStar).card := by omega
    have h2 : (stEnd.active \ tightBuyers stEnd).card ≤ Fintype.card B := Finset.card_le_univ _
    have h3 := Nat.mul_le_mul_right (Fintype.card B + 1) h1
    nlinarith
  · have hGeq_eq : eqGoods stEnd pStar = eqGoods st₀ pStar :=
      (Finset.eq_of_subset_of_card_le hGeq_sub (by omega)).symm
    have hno_new : ∀ j : G, stEnd.p j = pStar j → st₀.p j = pStar j := fun j hj => by
      have hmem : j ∈ eqGoods stEnd pStar := by simp [eqGoods, hj]
      rw [hGeq_eq] at hmem
      simpa [eqGoods] using hmem
    let I₀ : Finset B := st₀.active.filter fun i => surplus st₀.capB f₀ i = hstep.delta0
    let J₀ : Finset G := neighborB st₀.edge I₀
    by_cases hJ₀_hit : ∃ j ∈ J₀, st₀.p j = pStar j
    · -- Case A: some `j ∈ J₀` is already at `p* j`, so `iters = 1`, `θ = 1`, `stEnd.p = st₀.p`,
      -- Type I is impossible, and Type II/III strictly shrinks `st.active \ tightBuyers st`!
      obtain ⟨jHit, hjHitJ₀, hjHit_eq⟩ := hJ₀_hit
      have hiters1 : hstep.iters = 1 := by
        by_contra hne
        have hpos : 0 < hstep.iters - 1 := by have := hstep.iters_pos; omega
        have hlt := hstep.chain.first_strict hpos hjHitJ₀
        have hle_pre : hstep.stPre.p jHit ≤ pStar jHit :=
          hstep.stPre.price_le_equilibrium hnd heq jHit
        linarith
      have hsub0 : hstep.iters - 1 = 0 := by omega
      have hch0 : IterChain 0 st₀ f₀ I₀ hstep.stPre hstep.fPre hstep.IPre := by
        simpa only [hsub0] using hstep.chain
      obtain ⟨hstPre_eq, hfPre_eq, hIPre_eq⟩ := hch0.eq_of_zero
      obtain ⟨θ, stMid, fMid, hθ1, hpMid, hactMid, hIMid, hrMid, _, _, _, _, _, hrest⟩ :=
        hstep.final_event
      have hθ_eq1 : θ = 1 := by
        have h1 : stMid.p jHit = θ * st₀.p jHit := by
          rw [hpMid]; dsimp only; rw [← hstPre_eq, ← hIPre_eq, ite_eq_left hjHitJ₀]
        have hle := stMid.price_le_equilibrium hnd heq jHit
        rw [h1, hjHit_eq] at hle
        nlinarith [heq.price_pos jHit]
      have hpMid_eq : stMid.p = st₀.p := by
        ext j; rw [hpMid]; dsimp only; rw [← hstPre_eq, hθ_eq1, one_mul]; split_ifs <;> rfl
      have htight_sub : ∀ st' : AlgState M, st'.p = st₀.p → st'.active ⊆ st₀.active →
          (∀ i : B, st₀.r i ≤ st'.r i) →
          st'.active \ tightBuyers st' ⊆ st₀.active \ tightBuyers st₀ := by
        intro st' hp' hact' hr' i hi
        obtain ⟨hi_act', hi_notT'⟩ := Finset.mem_sdiff.mp hi
        refine Finset.mem_sdiff.mpr ⟨hact' hi_act', fun hiT₀ => hi_notT' ?_⟩
        simp only [tightBuyers, Finset.mem_filter, Finset.mem_univ, true_and] at hiT₀ ⊢
        obtain ⟨S, hStight₀, hi_nb₀⟩ := hiT₀
        have hcap_le : ∀ b : B, st'.capB b ≤ st₀.capB b := fun b => by
          rw [AlgState.capB_eq, AlgState.capB_eq]; linarith [hr' b]
        have hnb_sub : neighborG st'.edge S ⊆ neighborG st₀.edge S := fun b hb => by
          obtain ⟨g, hgS, hb_act', hmg⟩ := mem_neighborG.mp hb
          exact mem_neighborG.mpr ⟨g, hgS, hact' hb_act', hp' ▸ hmg⟩
        have hStight' : IsTightSet st'.p st'.capB st'.edge S := by
          refine ⟨hStight₀.1, le_antisymm ?_ ?_⟩
          · rw [AlgState.capB_eq_leftover]; exact st'.invariant S
          · calc worthB st'.capB (neighborG st'.edge S)
                ≤ worthB st₀.capB (neighborG st'.edge S) := by
                  rw [worthB_eq_sum, worthB_eq_sum]
                  exact Finset.sum_le_sum fun b _ => hcap_le b
              _ ≤ worthB st₀.capB (neighborG st₀.edge S) := by
                  rw [worthB_eq_sum, worthB_eq_sum]
                  exact Finset.sum_le_sum_of_subset_of_nonneg hnb_sub
                    fun b _ _ => st₀.capB_nonneg b
              _ = worthG st₀.p S := hStight₀.2.symm
              _ = worthG st'.p S := by rw [hp']
        obtain ⟨g, hgS, _, hmg⟩ := mem_neighborG.mp hi_nb₀
        exact ⟨S, hStight', mem_neighborG.mpr ⟨g, hgS, hi_act', hp'.symm ▸ hmg⟩⟩
      have hI₀_notTight : ∀ i ∈ I₀, i ∉ tightBuyers st₀ := by
        intro i hiI₀ hiT
        simp only [tightBuyers, Finset.mem_filter, Finset.mem_univ, true_and] at hiT
        obtain ⟨S, hStight, hi_nb⟩ := hiT
        have hsat₀ : ∀ g : G, goodFlow f₀ g = st₀.p g := fun g =>
          hstep.f₀_bal.isMaxFlow.goodFlow_eq st₀.price_nonneg st₀.capB_nonneg
            (st₀.capB_eq_leftover.symm ▸ st₀.invariant) g
        have hsurp0 := (saturating_flow_on_tight hstep.f₀_bal.1 hsat₀ hStight.2).1 i hi_nb
        have hsurp_eq : surplus st₀.capB f₀ i = hstep.delta0 := (Finset.mem_filter.mp hiI₀).2
        linarith [hstep.delta0_pos]
      cases kind with
      | typeI =>
        obtain ⟨_, _, S, hSJ, ⟨jS, hjS⟩, hStight⟩ := hrest
        rw [← hstPre_eq, ← hIPre_eq] at hSJ hStight
        rw [← hIPre_eq] at hIMid
        rw [← hstPre_eq] at hrMid
        let E_I : B → G → Prop := fun i j => i ∈ I₀ ∧ st₀.edge i j
        let T : Finset B := neighborG E_I S
        obtain ⟨iS, hiSI₀, hE_iS⟩ := mem_neighborB.mp (hSJ hjS)
        have hiST : iS ∈ T := mem_neighborG.mpr ⟨jS, hjS, hiSI₀, hE_iS⟩
        have hsat₀ : ∀ g : G, goodFlow f₀ g = st₀.p g := fun g =>
          hstep.f₀_bal.isMaxFlow.goodFlow_eq st₀.price_nonneg st₀.capB_nonneg
            (st₀.capB_eq_leftover.symm ▸ st₀.invariant) g
        have hI₀_closed : ∀ b ∉ I₀, ∀ i ∈ I₀,
            ¬ Relation.ReflTransGen (BipResAdj st₀.edge f₀) (.inr b) (.inr i) := by
          simpa only [← hstPre_eq, ← hfPre_eq, ← hIPre_eq] using hstep.IPre_closed
        have hf₀_out : ∀ g ∈ J₀, ∀ b ∉ I₀, f₀ g b = 0 := fun g hg b hb =>
          flow_zero_from_neighborB_of_no_resPath hstep.f₀_bal.1 I₀ hI₀_closed hg hb
        have hw_le : worthG st₀.p S ≤ worthB st₀.capB T - ∑ i ∈ T, surplus st₀.capB f₀ i := by
          have hsum_s : worthB st₀.capB T - ∑ i ∈ T, surplus st₀.capB f₀ i =
              ∑ i ∈ T, buyerFlow f₀ i := by
            rw [worthB_eq_sum]; simp only [surplus_eq_sub_buyerFlow, Finset.sum_sub_distrib]; ring
          rw [hsum_s, worthG_eq_sum]
          calc ∑ g ∈ S, st₀.p g
              = ∑ g ∈ S, goodFlow f₀ g := Finset.sum_congr rfl fun g _ => (hsat₀ g).symm
            _ = ∑ g ∈ S, ∑ i ∈ T, f₀ g i := by
                refine Finset.sum_congr rfl fun g hgS => by
                  rw [goodFlow_eq_sum]
                  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
                  by_cases hiI : i ∈ I₀
                  · exact hstep.f₀_bal.1.2.1 g i fun hE =>
                      hi (mem_neighborG.mpr ⟨g, hgS, hiI, hE⟩)
                  · exact hf₀_out g (hSJ hgS) i hiI
            _ = ∑ i ∈ T, ∑ g ∈ S, f₀ g i := Finset.sum_comm
            _ ≤ ∑ i ∈ T, buyerFlow f₀ i := Finset.sum_le_sum fun i _ => by
                rw [buyerFlow_eq_sum]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                  fun g _ _ => hstep.f₀_bal.1.1 g i
        have hwT_eq : worthB stMid.capB T = worthB st₀.capB T := by
          rw [worthB_eq_sum, worthB_eq_sum]
          exact Finset.sum_congr rfl fun i hi => by
            obtain ⟨_, _, hiI, _⟩ := mem_neighborG.mp hi
            simp [AlgState.capB_eq, hrMid i (hIMid hiI)]
        have hsurp_pos : 0 < ∑ i ∈ T, surplus st₀.capB f₀ i := by
          have h1 : hstep.delta0 ≤ ∑ i ∈ T, surplus st₀.capB f₀ i := by
            have heq_iS : surplus st₀.capB f₀ iS = hstep.delta0 := (Finset.mem_filter.mp hiSI₀).2
            rw [← heq_iS]
            exact Finset.single_le_sum (fun i _ => surplus_nonneg hstep.f₀_bal.1 i) hiST
          linarith [hstep.delta0_pos]
        rw [hpMid_eq, hwT_eq] at hStight
        linarith
      | typeII =>
        obtain ⟨i₀, hi₀I, _, hpE, hactE, _⟩ := hrest
        have hi₀I₀ : i₀ ∈ I₀ := hIPre_eq ▸ hi₀I
        have hpEnd : stEnd.p = st₀.p := hpE.trans hpMid_eq
        have hsub := htight_sub stEnd hpEnd hstep.active_sub hstep.ret_mono
        have hi₀_in : i₀ ∈ st₀.active \ tightBuyers st₀ :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hi₀I₀).1, hI₀_notTight i₀ hi₀I₀⟩
        have hi₀_out : i₀ ∉ stEnd.active \ tightBuyers stEnd := fun h =>
          (Finset.mem_erase.mp (hactE ▸ (Finset.mem_sdiff.mp h).1)).1 rfl
        have hlt_card : (stEnd.active \ tightBuyers stEnd).card <
            (st₀.active \ tightBuyers st₀).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, fun heq_s => hi₀_out (heq_s ▸ hi₀_in)⟩)
        dsimp only [lexMeasure]; rw [hGeq_eq]; omega
      | typeIII =>
        obtain ⟨i₀, hi₀I, _, hpE, hactE, _, S, _, _, _, _, _, hi₀_nb, _, _, hStight⟩ := hrest
        have hi₀I₀ : i₀ ∈ I₀ := hIPre_eq ▸ hi₀I
        have hpEnd : stEnd.p = st₀.p := hpE.trans hpMid_eq
        have hsub := htight_sub stEnd hpEnd hstep.active_sub hstep.ret_mono
        have hi₀_in : i₀ ∈ st₀.active \ tightBuyers st₀ :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hi₀I₀).1, hI₀_notTight i₀ hi₀I₀⟩
        have hi₀_tightEnd : i₀ ∈ tightBuyers stEnd := by
          simp only [tightBuyers, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨S, hStight, (AlgState.edge_congr hpE hactE).symm ▸ hi₀_nb⟩
        have hi₀_out : i₀ ∉ stEnd.active \ tightBuyers stEnd := fun h =>
          (Finset.mem_sdiff.mp h).2 hi₀_tightEnd
        have hlt_card : (stEnd.active \ tightBuyers stEnd).card <
            (st₀.active \ tightBuyers st₀).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, fun heq_s => hi₀_out (heq_s ▸ hi₀_in)⟩)
        dsimp only [lexMeasure]; rw [hGeq_eq]; omega
    · -- Case B: `∀ j ∈ J₀, st₀.p j < pStar j`, yet `G_eq(stEnd) = G_eq(st₀)` — CONTRADICTION!
      push Not at hJ₀_hit
      have hJ₀_lt : ∀ j ∈ J₀, st₀.p j < pStar j := fun j hj =>
        lt_of_le_of_ne (st₀.price_le_equilibrium hnd heq j) (hJ₀_hit j hj)
      obtain ⟨θ, stMid, fMid, hθ1, hpMid, hactMid, hIMid, hrMid, hIkeep, hUinv, _, _, _, hrest⟩ :=
        hstep.final_event
      have hpMid_le_End : ∀ j : G, stMid.p j ≤ stEnd.p j := by
        cases kind with
        | typeI => obtain ⟨hstE, _⟩ := hrest; intro j; rw [hstE]
        | typeII => obtain ⟨_, _, _, hpE, _⟩ := hrest; intro j; rw [hpE]
        | typeIII => obtain ⟨_, _, _, hpE, _⟩ := hrest; intro j; rw [hpE]
      have hpPre_le_Mid : ∀ j : G, hstep.stPre.p j ≤ stMid.p j := fun j => by
        rw [hpMid]; dsimp only
        split_ifs; exacts [by nlinarith [hstep.stPre.price_pos j], le_rfl]
      have hno_newPre : ∀ j : G, hstep.stPre.p j = pStar j → st₀.p j = pStar j := fun j hj =>
        hno_new j (le_antisymm (stEnd.price_le_equilibrium hnd heq j)
          (hj ▸ (hpPre_le_Mid j).trans (hpMid_le_End j)))
      have hJPre_lt : ∀ j ∈ neighborB hstep.stPre.edge hstep.IPre, hstep.stPre.p j < pStar j :=
        hstep.chain.lt_price_of_no_new_eq hnd hU hm hu huU heq hclose hno_newPre hJ₀_lt
      have hJPre_Mid_lt : ∀ j ∈ neighborB hstep.stPre.edge hstep.IPre, stMid.p j < pStar j := by
        intro j hj
        refine lt_of_le_of_ne (stMid.price_le_equilibrium hnd heq j) fun hMidEq => ?_
        have h0eq := hno_new j (le_antisymm (stEnd.price_le_equilibrium hnd heq j)
          (hMidEq ▸ hpMid_le_End j))
        have hPreeq : hstep.stPre.p j = pStar j :=
          le_antisymm (hstep.stPre.price_le_equilibrium hnd heq j) (h0eq ▸ hstep.chain.price_mono j)
        linarith [hJPre_lt j hj]
      have hcloseMid : ∑ j : G, (pStar j - stMid.p j) < closeThreshold (Fintype.card G) U := by
        refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ => ?_) hclose
        linarith [hstep.chain.price_mono j, hpPre_le_Mid j]
      exfalso
      cases kind with
      | typeI =>
        obtain ⟨_, _, S, hSJ, ⟨j₀, hj₀S⟩, hStight⟩ := hrest
        let E_I : B → G → Prop := fun i j => i ∈ hstep.IPre ∧ hstep.stPre.edge i j
        let adjS : G → G → Prop := fun u v =>
          u ∈ S ∧ v ∈ S ∧ ∃ i : B, E_I i u ∧ E_I i v
        let C : Finset G := S.filter fun u => Relation.ReflTransGen adjS j₀ u
        have hj₀C : j₀ ∈ C := Finset.mem_filter.mpr ⟨hj₀S, Relation.ReflTransGen.refl⟩
        have hC_sub_S : C ⊆ S := Finset.filter_subset _ _
        have hC_ne : C.Nonempty := ⟨j₀, hj₀C⟩
        have hdisj_nb : Disjoint (neighborG E_I C) (neighborG E_I (S \ C)) := by
          rw [Finset.disjoint_left]
          intro i hiC hiSC
          obtain ⟨u, huC, hEiu⟩ := mem_neighborG.mp hiC
          obtain ⟨v, hvSC, hEiv⟩ := mem_neighborG.mp hiSC
          have huS : u ∈ S := hC_sub_S huC
          have hvS : v ∈ S := (Finset.mem_sdiff.mp hvSC).1
          have hpath_u := (Finset.mem_filter.mp huC).2
          have hpath_v := hpath_u.tail ⟨huS, hvS, i, hEiu, hEiv⟩
          exact (Finset.mem_sdiff.mp hvSC).2 (Finset.mem_filter.mpr ⟨hvS, hpath_v⟩)
        have hunion_nb : neighborG E_I C ∪ neighborG E_I (S \ C) = neighborG E_I S := by
          ext i; simp only [Finset.mem_union, mem_neighborG, Finset.mem_sdiff]
          constructor
          · rintro (⟨u, huC, hE⟩ | ⟨v, ⟨hvS, _⟩, hE⟩)
            · exact ⟨u, hC_sub_S huC, hE⟩
            · exact ⟨v, hvS, hE⟩
          · rintro ⟨u, huS, hE⟩
            by_cases huC : u ∈ C
            · exact Or.inl ⟨u, huC, hE⟩
            · exact Or.inr ⟨u, ⟨huS, huC⟩, hE⟩
        have hC_le : worthG stMid.p C ≤ worthB stMid.capB (neighborG E_I C) :=
          hUinv C (hC_sub_S.trans hSJ)
        have hSC_le : worthG stMid.p (S \ C) ≤ worthB stMid.capB (neighborG E_I (S \ C)) :=
          hUinv (S \ C) (Finset.sdiff_subset.trans hSJ)
        have hwG_split : worthG stMid.p C + worthG stMid.p (S \ C) = worthG stMid.p S := by
          simp only [worthG_eq_sum]
          linarith [Finset.sum_sdiff hC_sub_S (f := stMid.p)]
        have hwB_split : worthB stMid.capB (neighborG E_I C) +
            worthB stMid.capB (neighborG E_I (S \ C)) = worthB stMid.capB (neighborG E_I S) := by
          simp only [worthB_eq_sum, ← Finset.sum_union hdisj_nb, hunion_nb]
        have hC_tight : worthG stMid.p C = worthB stMid.capB (neighborG E_I C) := by linarith
        have hr_zero_C : ∀ i ∈ neighborG E_I C, stMid.r i = 0 := by
          intro i hi
          obtain ⟨u, huC, hiI, hEiu⟩ := mem_neighborG.mp hi
          by_contra hne
          have hrpos : 0 < stMid.r i := lt_of_le_of_ne (stMid.ret_nonneg i) (Ne.symm hne)
          have hα1 := stMid.ret_pos_mbpb_eq_one i (hIMid hiI) hrpos
          have hmu := hIkeep i hiI u hEiu
          have heq_u := mbpb_eq_one_imp_price_eq hnd hU hm hu huU heq stMid hcloseMid hα1 hmu
          linarith [hJPre_Mid_lt u (hSJ (hC_sub_S huC))]
        have hworthB_nat : worthB stMid.capB (neighborG E_I C) =
            ((∑ i ∈ neighborG E_I C, mNat i : ℕ) : ℝ) := by
          rw [worthB_eq_sum, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [AlgState.capB_eq, hr_zero_C i hi, sub_zero, hm i]
        have hC_conn : ∀ A : Finset G, A.Nonempty → A ⊂ C →
            ∃ u ∈ A, ∃ v ∈ C \ A, ∃ i : B,
              M.IsMbpbGood pStar i u ∧ M.IsMbpbGood pStar i v ∧ 0 < uNat i u ∧ 0 < uNat i v := by
          intro A hAne hAC
          have hA_sub_C : A ⊆ C := hAC.subset
          have hex_cross : ∃ u ∈ A, ∃ v ∈ C \ A, adjS u v := by
            by_cases hj₀A : j₀ ∈ A
            · obtain ⟨w, hwCA⟩ := Finset.nonempty_of_ne_empty
                (Finset.sdiff_eq_empty_iff_subset.not.mpr hAC.not_subset)
              have hwC : w ∈ C := (Finset.mem_sdiff.mp hwCA).1
              have hpath := (Finset.mem_filter.mp hwC).2
              have hwalk : ∀ x, Relation.ReflTransGen adjS j₀ x → x ∈ C → x ∉ A →
                  ∃ u ∈ A, ∃ v ∈ C \ A, adjS u v := by
                intro x hx
                induction hx with
                | refl => intro _ hnot; exact absurd hj₀A hnot
                | @tail y z hpy hyz ih =>
                  intro hzC hzNotA
                  have hyC : y ∈ C := Finset.mem_filter.mpr ⟨hyz.1, hpy⟩
                  by_cases hyA : y ∈ A
                  · exact ⟨y, hyA, z, Finset.mem_sdiff.mpr ⟨hzC, hzNotA⟩, hyz⟩
                  · exact ih hyC hyA
              exact hwalk w hpath hwC (Finset.mem_sdiff.mp hwCA).2
            · obtain ⟨w, hwA⟩ := hAne
              have hwC : w ∈ C := hA_sub_C hwA
              have hpath := (Finset.mem_filter.mp hwC).2
              have hwalk : ∀ x, Relation.ReflTransGen adjS j₀ x → x ∈ C → x ∈ A →
                  ∃ u ∈ A, ∃ v ∈ C \ A, adjS u v := by
                intro x hx
                induction hx with
                | refl => intro _ hin; exact absurd hin hj₀A
                | @tail y z hpy hyz ih =>
                  intro hzC hzA
                  have hyC : y ∈ C := Finset.mem_filter.mpr ⟨hyz.1, hpy⟩
                  by_cases hyA : y ∈ A
                  · exact ih hyC hyA
                  · exact ⟨z, hzA, y, Finset.mem_sdiff.mpr ⟨hyC, hyA⟩,
                      ⟨hyz.2.1, hyz.1, let ⟨i, h1, h2⟩ := hyz.2.2; ⟨i, h2, h1⟩⟩⟩
              exact hwalk w hpath hwC hwA
          obtain ⟨u, huA, v, hvCA, _, _, i, ⟨hiI, hEiu⟩, ⟨_, hEiv⟩⟩ := hex_cross
          have hmuMid := hIkeep i hiI u hEiu
          have hmvMid := hIkeep i hiI v hEiv
          have hmuStar := mbpb_subset_of_close hnd hU hm hu huU heq stMid hcloseMid i u hmuMid
          have hmvStar := mbpb_subset_of_close hnd hU hm hu huU heq stMid hcloseMid i v hmvMid
          have hu_pos : 0 < uNat i u := by
            have h1 : 1 ≤ M.utility i u / stMid.p u := by
              rw [← M.bangPerBuck_eq, hmuMid]; exact stMid.active_mbpb_ge_one i (hIMid hiI)
            have h2 : 0 < M.utility i u := by
              have := (le_div_iff₀ (stMid.price_pos u)).mp h1; linarith [stMid.price_pos u]
            rw [hu i u] at h2; exact Nat.cast_pos.mp h2
          have hv_pos : 0 < uNat i v := by
            have h1 : 1 ≤ M.utility i v / stMid.p v := by
              rw [← M.bangPerBuck_eq, hmvMid]; exact stMid.active_mbpb_ge_one i (hIMid hiI)
            have h2 : 0 < M.utility i v := by
              have := (le_div_iff₀ (stMid.price_pos v)).mp h1; linarith [stMid.price_pos v]
            rw [hu i v] at h2; exact Nat.cast_pos.mp h2
          exact ⟨u, huA, v, hvCA, i, hmuStar, hmvStar, hu_pos, hv_pos⟩
        obtain ⟨numC, denC, hdenC_pos, hdenC_le, hsum_C⟩ :=
          exists_connected_sum_denom hnd hU hm hu huU heq C hC_ne hC_conn
        have hC_lt : worthG stMid.p C < ∑ j ∈ C, pStar j := by
          rw [worthG_eq_sum]
          exact Finset.sum_lt_sum (fun j hj => (hJPre_Mid_lt j (hSJ (hC_sub_S hj))).le)
            ⟨j₀, hj₀C, hJPre_Mid_lt j₀ (hSJ (hC_sub_S hj₀C))⟩
        have hnat_lt : (∑ i ∈ neighborG E_I C, mNat i) * denC < numC := by
          have h1 : ((∑ i ∈ neighborG E_I C, mNat i : ℕ) : ℝ) < (numC : ℝ) / (denC : ℝ) := by
            rw [← hworthB_nat, ← hC_tight, ← hsum_C]; exact hC_lt
          have h2 := (lt_div_iff₀ (Nat.cast_pos.mpr hdenC_pos)).mp h1
          exact_mod_cast h2
        have hdiff_ge : 1 / (denC : ℝ) ≤ ∑ j ∈ C, (pStar j - stMid.p j) := by
          rw [Finset.sum_sub_distrib, ← worthG_eq_sum stMid.p C, hC_tight, hworthB_nat, hsum_C,
            div_le_iff₀ (Nat.cast_pos.mpr hdenC_pos)]
          have h1 : (((∑ i ∈ neighborG E_I C, mNat i) * denC : ℕ) : ℝ) + 1 ≤ (numC : ℝ) := by
            exact_mod_cast hnat_lt
          have hdC : (denC : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdenC_pos.ne'
          have h2 : ((numC : ℝ) / (denC : ℝ) - ((∑ i ∈ neighborG E_I C, mNat i : ℕ) : ℝ)) *
              (denC : ℝ) = (numC : ℝ) - (((∑ i ∈ neighborG E_I C, mNat i) * denC : ℕ) : ℝ) := by
            push_cast; field_simp [hdC]
          linarith
        have hdenC_le_ε : (denC : ℝ) ≤
            (U : ℝ) * ((Fintype.card G : ℝ) * (U : ℝ) ^ (Fintype.card G - 1)) ^ 2 := by
          have h1 : (denC : ℝ) ≤ (Fintype.card G : ℝ) * (U : ℝ) ^ (2 * (Fintype.card G - 1)) := by
            exact_mod_cast hdenC_le
          have hm1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) :=
            Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨j₀⟩)
          have hU1 : (1 : ℝ) ≤ (U : ℝ) := Nat.one_le_cast.mpr hU
          have hpow : ((Fintype.card G : ℝ) * (U : ℝ) ^ (Fintype.card G - 1)) ^ 2 =
              (Fintype.card G : ℝ) ^ 2 * (U : ℝ) ^ (2 * (Fintype.card G - 1)) := by
            rw [mul_pow, ← pow_mul, mul_comm (Fintype.card G - 1) 2]
          rw [hpow]
          have hnn : 0 ≤ (U : ℝ) ^ (2 * (Fintype.card G - 1)) := by positivity
          have h2 : (Fintype.card G : ℝ) ≤ (U : ℝ) * (Fintype.card G : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hε_le : closeThreshold (Fintype.card G) U ≤ 1 / (denC : ℝ) :=
          one_div_le_one_div_of_le (Nat.cast_pos.mpr hdenC_pos) hdenC_le_ε
        have hC_le_all : ∑ j ∈ C, (pStar j - stMid.p j) ≤ ∑ j : G, (pStar j - stMid.p j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
            fun j _ _ => by linarith [stMid.price_le_equilibrium hnd heq j]
        linarith
      | typeII =>
        obtain ⟨i₀, hi₀I, hα1, _, _, _⟩ := hrest
        have hGne : Nonempty G :=
          Fintype.card_pos_iff.mp (hstep.iters_pos.trans hstep.iters_le_goods)
        obtain ⟨j, hj⟩ := @ArcticAuction.exists_mbpb_good _ _ _ hGne M hstep.stPre.p i₀
        have hE : hstep.stPre.edge i₀ j := ⟨hstep.IPre_sub hi₀I, hj⟩
        have hmjMid := hIkeep i₀ hi₀I j hE
        have heq_j := mbpb_eq_one_imp_price_eq hnd hU hm hu huU heq stMid hcloseMid hα1 hmjMid
        linarith [hJPre_Mid_lt j (mem_neighborB.mpr ⟨i₀, hi₀I, hE⟩)]
      | typeIII =>
        obtain ⟨i₀, hi₀I, hα1, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hrest
        have hGne : Nonempty G :=
          Fintype.card_pos_iff.mp (hstep.iters_pos.trans hstep.iters_le_goods)
        obtain ⟨j, hj⟩ := @ArcticAuction.exists_mbpb_good _ _ _ hGne M hstep.stPre.p i₀
        have hE : hstep.stPre.edge i₀ j := ⟨hstep.IPre_sub hi₀I, hj⟩
        have hmjMid := hIkeep i₀ hi₀I j hE
        have heq_j := mbpb_eq_one_imp_price_eq hnd hU hm hu huU heq stMid hcloseMid hα1 hmjMid
        linarith [hJPre_Mid_lt j (mem_neighborB.mpr ⟨i₀, hi₀I, hE⟩)]

/-- Starting from any `AlgState` already inside the `closeThreshold` neighborhood, Algorithm 1
terminates at `Φ = 0` in at most `lexMeasure st pStar` additional phases. -/
theorem exists_post_threshold_tail [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G}
    (hnd : M.IsNonDegenerate) {mNat : B → ℕ} {uNat : B → G → ℕ} {U : ℕ} (hU : 1 ≤ U)
    (hm : ∀ i : B, M.budget i = (mNat i : ℝ))
    (hu : ∀ i : B, ∀ j : G, M.utility i j = (uNat i j : ℝ))
    (huU : ∀ i : B, ∀ j : G, uNat i j ≤ U)
    {xStar : B → G → ℝ} {sStar : B → ℝ} {pStar : G → ℝ}
    (heq : M.IsEquilibrium xStar sStar pStar) :
    ∀ (L : ℕ) (st : AlgState M) (f : G → B → ℝ),
      IsBalancedFlow st.p st.capB st.edge f →
      ∑ j : G, (pStar j - st.p j) < closeThreshold (Fintype.card G) U →
      lexMeasure st pStar ≤ L →
      ∃ (K : ℕ) (sts : Fin (K + 1) → AlgState M) (fs : Fin (K + 1) → G → B → ℝ)
        (kinds : Fin K → PhaseType),
        K ≤ L ∧ sts 0 = st ∧ fs 0 = f ∧
        (∀ t : Fin K, Nonempty (PhaseStep (sts t.castSucc) (sts t.succ) (fs t.castSucc)
          (fs t.succ) (kinds t))) ∧
        IsBalancedFlow (sts ⟨K, Nat.lt_succ_self K⟩).p (sts ⟨K, Nat.lt_succ_self K⟩).capB
          (sts ⟨K, Nat.lt_succ_self K⟩).edge (fs ⟨K, Nat.lt_succ_self K⟩) ∧
        potential (sts ⟨K, Nat.lt_succ_self K⟩).capB (fs ⟨K, Nat.lt_succ_self K⟩) = 0 := by
  intro L
  induction L with
  | zero =>
    intro st f hf hclose hlex
    have hpot0 : potential st.capB f = 0 := by
      by_contra hne
      have hpos : 0 < potential st.capB f :=
        lt_of_le_of_ne (by rw [potential_eq_sum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Ne.symm hne)
      obtain ⟨st₁, f₁, kind₁, ⟨hstep⟩⟩ := exists_phaseStep st hf hpos
      have hlt := post_threshold_lex_decrease hnd hU hm hu huU heq hstep hclose
      omega
    exact ⟨0, fun _ => st, fun _ => f, Fin.elim0, le_rfl, rfl, rfl, fun t => Fin.elim0 t, hf, hpot0⟩
  | succ L ih =>
    intro st f hf hclose hlex
    by_cases hpot0 : potential st.capB f = 0
    · exact ⟨0, fun _ => st, fun _ => f, Fin.elim0, Nat.zero_le _, rfl, rfl, fun t => Fin.elim0 t,
        hf, hpot0⟩
    · have hpos : 0 < potential st.capB f :=
        lt_of_le_of_ne (by rw [potential_eq_sum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Ne.symm hpot0)
      obtain ⟨st₁, f₁, kind₁, ⟨hstep⟩⟩ := exists_phaseStep st hf hpos
      have hlt := post_threshold_lex_decrease hnd hU hm hu huU heq hstep hclose
      have hclose₁ : ∑ j : G, (pStar j - st₁.p j) < closeThreshold (Fintype.card G) U :=
        lt_of_le_of_lt (Finset.sum_le_sum fun j _ => by linarith [hstep.price_mono j]) hclose
      obtain ⟨K, sts, fs, kinds, hKL, hs0, hf0, hsteps, hendBal, hendPot⟩ :=
        ih st₁ f₁ hstep.fEnd_bal hclose₁ (by omega)
      let sts' : Fin (K + 2) → AlgState M := Fin.cons (α := fun _ => AlgState M) st sts
      let fs' : Fin (K + 2) → G → B → ℝ := Fin.cons (α := fun _ => G → B → ℝ) f fs
      let kinds' : Fin (K + 1) → PhaseType := Fin.cons (α := fun _ => PhaseType) kind₁ kinds
      have hlast_s : sts' ⟨K + 1, Nat.lt_succ_self (K + 1)⟩ =
          sts ⟨K, Nat.lt_succ_self K⟩ := by
        change Fin.cons (α := fun _ => AlgState M) st sts (Fin.succ ⟨K, Nat.lt_succ_self K⟩) = _
        exact Fin.cons_succ (α := fun _ => AlgState M) st sts ⟨K, Nat.lt_succ_self K⟩
      have hlast_f : fs' ⟨K + 1, Nat.lt_succ_self (K + 1)⟩ =
          fs ⟨K, Nat.lt_succ_self K⟩ := by
        change Fin.cons (α := fun _ => G → B → ℝ) f fs (Fin.succ ⟨K, Nat.lt_succ_self K⟩) = _
        exact Fin.cons_succ (α := fun _ => G → B → ℝ) f fs ⟨K, Nat.lt_succ_self K⟩
      refine ⟨K + 1, sts', fs', kinds',
        Nat.succ_le_succ hKL, rfl, rfl, fun t => ?_, ?_, ?_⟩
      · refine Fin.cases ?_ (fun t' => ?_) t
        · have hcs : sts' (0 : Fin (K + 1)).castSucc = st := rfl
          have hsc : sts' (0 : Fin (K + 1)).succ = st₁ := by
            simpa only [sts', Fin.cons_succ] using hs0
          have hfcs : fs' (0 : Fin (K + 1)).castSucc = f := rfl
          have hfsc : fs' (0 : Fin (K + 1)).succ = f₁ := by
            simpa only [fs', Fin.cons_succ] using hf0
          rw [hcs, hsc, hfcs, hfsc]
          exact ⟨hstep⟩
        · have hcs : sts' t'.succ.castSucc = sts t'.castSucc := by
            change Fin.cons (α := fun _ => AlgState M) st sts (Fin.succ t'.castSucc) = _
            exact Fin.cons_succ (α := fun _ => AlgState M) st sts t'.castSucc
          have hsc : sts' t'.succ.succ = sts t'.succ :=
            Fin.cons_succ (α := fun _ => AlgState M) st sts t'.succ
          have hfcs : fs' t'.succ.castSucc = fs t'.castSucc := by
            change Fin.cons (α := fun _ => G → B → ℝ) f fs (Fin.succ t'.castSucc) = _
            exact Fin.cons_succ (α := fun _ => G → B → ℝ) f fs t'.castSucc
          have hfsc : fs' t'.succ.succ = fs t'.succ :=
            Fin.cons_succ (α := fun _ => G → B → ℝ) f fs t'.succ
          have hkc : kinds' t'.succ = kinds t' :=
            Fin.cons_succ (α := fun _ => PhaseType) kind₁ kinds t'
          rw [hcs, hsc, hfcs, hfsc, hkc]
          exact hsteps t'
      · rw [hlast_s, hlast_f]; exact hendBal
      · rw [hlast_s, hlast_f]; exact hendPot

end PostThreshold

end Papers.arxiv_2511_21637
