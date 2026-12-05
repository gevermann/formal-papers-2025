module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.MajorityAmplification

/-!
# Deterministic Worklist Interval Splitting for Distinct-Degree Factorization

This module formalizes the deterministic binary worklist interval-splitting subroutine
`worklistSplitProg` for the recursive splitting distinct-degree factorization framework of
Chris Umans and Siki Wang, `arXiv:2511.10851` (Section 2), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_10851.worklistSplitProg`: universe-polymorphic structured program
  recursively splitting `(f, [1, k])` into leaves `(h_r, i_r)` with `h_r ∣ g i_r` and
  `∏ h_r = f`.
* `Papers.arxiv_2511_10851.ValidLeaf`, `Papers.arxiv_2511_10851.worklistSplitProg_spec`:
  monicity, squarefreeness, degree-sum, leaf-count, and `Õ(n · (log k)³)` dynamic bit-cost
  invariants.

## Source correspondence

* `distinct_degree_factor.tex` (`arXiv:2511.10851`):
  * Theorem 2.1 worklist splitting invariant (`\label{recur-split}`, lines 90–109):
    `worklistSplitProg`, `ValidLeaf`, `worklistSplitProg_spec`.

-/

public section

namespace Papers.arxiv_2511_10851

open Polynomial
open scoped BigOperators

universe u

/-! ### Weighted Fold Cost and Worklist Interval-Splitting Phase -/

private lemma listFoldl_weighted_bitCost_le {R : Type u} [Field R] (mc : ℕ → ℕ → ℕ)
    {a s : Computability.ValTy} (xs : List (Computability.ValTy.Sem R a)) (M : ℕ)
    (w : Computability.ValTy.Sem R a → ℕ) (init : Computability.ValTy.Sem R s)
    (step : Computability.ValTy.Sem R s → Computability.ValTy.Sem R a →
      Computability.AlgExpr (Computability.ValTy.Sem R) s)
    (Inv : Computability.ValTy.Sem R s → Prop) (h0 : Inv init)
    (hstep : ∀ acc, Inv acc → ∀ x ∈ xs, 1 ≤ w x ∧
      Inv (Computability.evalExpr R (step acc x)) ∧
      Computability.bitCostExpr R mc (step acc x) ≤ w x * M) :
    Inv (Computability.evalExpr R (.listFoldl xs init step)) ∧
      Computability.bitCostExpr R mc (.listFoldl xs init step) ≤
        1 + (xs.map w).sum * (1 + M) := by
  induction xs generalizing init with
  | nil => exact ⟨h0, by rw [bitCostExpr_listFoldl, listFoldlCost_nil]; simp⟩
  | cons x tl ih =>
    obtain ⟨hw, h1, hc1⟩ := hstep init h0 x List.mem_cons_self
    obtain ⟨hTl, hcTl⟩ := ih (Computability.evalExpr R (step init x)) h1
      (fun acc ha y hy ↦ hstep acc ha y (List.mem_cons_of_mem x hy))
    refine ⟨hTl, ?_⟩
    rw [bitCostExpr_listFoldl] at hcTl
    rw [bitCostExpr_listFoldl, listFoldlCost_cons, List.map_cons, List.sum_cons]
    have hwx : 1 + w x * M ≤ w x * (1 + M) := by
      calc 1 + w x * M ≤ w x + w x * M := Nat.add_le_add_right hw _
        _ = w x * (1 + M) := by ring
    calc (1 + Computability.bitCostExpr R mc (step init x)) +
          Computability.listFoldlCost tl _ _ _
        ≤ w x * (1 + M) + (1 + (tl.map w).sum * (1 + M)) :=
          Nat.add_le_add ((Nat.add_le_add_left hc1 1).trans hwx) hcTl
      _ = 1 + (w x + (tl.map w).sum) * (1 + M) := by ring

private noncomputable def splitNodeStep {F : Type u} [Field F]
    (intervalEval : F[X] → ℕ → ℕ → F[X])
    (st : List (F[X] × ℕ × ℕ) × List (F[X] × ℕ)) (node : F[X] × ℕ × ℕ) :
    List (F[X] × ℕ × ℕ) × List (F[X] × ℕ) :=
  let h := node.1; let a := node.2.1; let b := node.2.2
  if b ≤ a then (st.1, (h, a) :: st.2)
  else
    let c := (a + b) / 2; let hLo := Computability.monicGcd h (intervalEval h a c)
    if Computability.propBool (hLo = 1) then ((h, (c + 1, b)) :: st.1, st.2)
    else if Computability.propBool (hLo = h) then ((h, (a, c)) :: st.1, st.2)
    else ((h /ₘ hLo, (c + 1, b)) :: (hLo, (a, c)) :: st.1, st.2)

private noncomputable def splitRoundFn {F : Type u} [Field F]
    (intervalEval : F[X] → ℕ → ℕ → F[X])
    (st : List (F[X] × ℕ × ℕ) × List (F[X] × ℕ)) :
    List (F[X] × ℕ × ℕ) × List (F[X] × ℕ) :=
  let res := st.1.foldl (splitNodeStep intervalEval) ([], st.2)
  (res.1.reverse, res.2)

private def splitBranchExpr {V : Computability.ValTy → Type u}
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    (nextA : V (.list (.prod .poly (.prod .nat .nat)))) (lvs : V (.list (.prod .poly .nat)))
    (h : V .poly) (a b : V .nat) :
    Computability.AlgExpr V
      (.prod (.list (.prod .poly (.prod .nat .nat))) (.list (.prod .poly .nat))) :=
  .letBind (.natAdd a b) fun s ↦ .letBind (.natLit 2) fun two ↦
  .letBind (.natDiv s two) fun c ↦ .letBind (.pair a c) fun ac ↦
  .letBind (.pair h ac) fun inp ↦ .letBind (intervalProg.expr inp) fun p ↦
  .letBind (.polyMonicGcd h p) fun hLo ↦ .letBind (.polyOne) fun oneP ↦
  .letBind (.polyEq hLo oneP) fun isOne ↦
  .ite isOne
    (.letBind (.natLit 1) fun oneN ↦ .letBind (.natAdd c oneN) fun c1 ↦
     .letBind (.pair c1 b) fun cb ↦ .letBind (.pair h cb) fun nd ↦
     .letBind (.cons nd nextA) fun nextA' ↦ .pair nextA' lvs)
    (.letBind (.polyEq hLo h) fun isFull ↦
     .ite isFull
       (.letBind (.pair h ac) fun nd ↦ .letBind (.cons nd nextA) fun nextA' ↦
        .pair nextA' lvs)
       (.letBind (.polyDivByMonic h hLo) fun hHi ↦
        .letBind (.natLit 1) fun oneN ↦ .letBind (.natAdd c oneN) fun c1 ↦
        .letBind (.pair c1 b) fun cb ↦ .letBind (.pair hHi cb) fun ndHi ↦
        .letBind (.pair hLo ac) fun ndLo ↦
        .letBind (.cons ndLo nextA) fun nextA1 ↦
        .letBind (.cons ndHi nextA1) fun nextA2 ↦ .pair nextA2 lvs))

private def splitNodeStepExpr {V : Computability.ValTy → Type u}
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    (st : V (.prod (.list (.prod .poly (.prod .nat .nat))) (.list (.prod .poly .nat))))
    (node : V (.prod .poly (.prod .nat .nat))) :
    Computability.AlgExpr V
      (.prod (.list (.prod .poly (.prod .nat .nat))) (.list (.prod .poly .nat))) :=
  .letBind (.fst st) fun nextA ↦ .letBind (.snd st) fun lvs ↦
  .letBind (.fst node) fun h ↦ .letBind (.snd node) fun ab ↦
  .letBind (.fst ab) fun a ↦ .letBind (.snd ab) fun b ↦
  .letBind (.natLe b a) fun isLeaf ↦
  .ite isLeaf
    (.letBind (.pair h a) fun ha ↦ .letBind (.cons ha lvs) fun lvs' ↦ .pair nextA lvs')
    (splitBranchExpr intervalProg nextA lvs h a b)

private def splitRoundExpr {V : Computability.ValTy → Type u}
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    (st : V (.prod (.list (.prod .poly (.prod .nat .nat))) (.list (.prod .poly .nat)))) :
    Computability.AlgExpr V
      (.prod (.list (.prod .poly (.prod .nat .nat))) (.list (.prod .poly .nat))) :=
  .letBind (.fst st) fun act ↦ .letBind (.snd st) fun lvs ↦
  .letBind .nil fun empA ↦ .letBind (.pair empA lvs) fun initSt ↦
  .letBind (.listFoldl act initSt (splitNodeStepExpr intervalProg)) fun res ↦
  .letBind (.fst res) fun nextRev ↦ .letBind (.snd res) fun lvs' ↦
  .letBind (.listReverse nextRev) fun nextA ↦ .pair nextA lvs'

/-- Deterministic worklist interval-splitting program factoring `(f, k)` into leaf divisors. -/
def worklistSplitProg
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly) :
    Computability.AlgProg.{u} (.prod .poly .nat) (.list (.prod .poly .nat)) where
  expr inp :=
    .letBind (.fst inp) fun f ↦ .letBind (.snd inp) fun k ↦
    .letBind (.natLit 1) fun oneN ↦ .letBind (.pair oneN k) fun r0 ↦
    .letBind (.pair f r0) fun nd0 ↦ .letBind .nil fun empA ↦
    .letBind (.cons nd0 empA) fun act0 ↦ .letBind .nil fun lvs0 ↦
    .letBind (.pair act0 lvs0) fun st0 ↦ .letBind (.natClog2 k) fun clogK ↦
    .letBind (.natAdd clogK oneN) fun rounds ↦
    .letBind (.natIter rounds st0 fun _ st ↦ splitRoundExpr intervalProg st) fun fin ↦
    .letBind (.snd fin) fun lvsRev ↦ .listReverse lvsRev

private def ValidNode {F : Type u} [Field F] (g : ℕ → F[X]) (k lenBound : ℕ)
    (node : F[X] × ℕ × ℕ) : Prop :=
  node.1.Monic ∧ Squarefree node.1 ∧ 1 ≤ node.1.natDegree ∧
    1 ≤ node.2.1 ∧ node.2.1 ≤ node.2.2 ∧ node.2.2 ≤ k ∧
    node.2.2 - node.2.1 + 1 ≤ lenBound ∧ node.1 ∣ ∏ i ∈ Finset.Icc node.2.1 node.2.2, g i

/-- Leaf invariant `(h, i)` with `h` monic squarefree of positive degree dividing `g i`. -/
@[expose] def ValidLeaf {F : Type u} [Field F] (g : ℕ → F[X]) (k : ℕ)
    (leaf : F[X] × ℕ) : Prop :=
  leaf.1.Monic ∧ Squarefree leaf.1 ∧ 1 ≤ leaf.1.natDegree ∧
    1 ≤ leaf.2 ∧ leaf.2 ≤ k ∧ leaf.1 ∣ g leaf.2

/-- Characterizing equivalence for `ValidLeaf`. -/
theorem validLeaf_iff {F : Type u} [Field F] (g : ℕ → F[X]) (k : ℕ) (leaf : F[X] × ℕ) :
    ValidLeaf g k leaf ↔
      leaf.1.Monic ∧ Squarefree leaf.1 ∧ 1 ≤ leaf.1.natDegree ∧
        1 ≤ leaf.2 ∧ leaf.2 ≤ k ∧ leaf.1 ∣ g leaf.2 := by rfl

private def WorklistInv {F : Type u} [Field F] (f : F[X]) (g : ℕ → F[X]) (k lenBound : ℕ)
    (st : List (F[X] × ℕ × ℕ) × List (F[X] × ℕ)) : Prop :=
  (∀ nd ∈ st.1, ValidNode g k lenBound nd) ∧ (∀ lf ∈ st.2, ValidLeaf g k lf) ∧
    (st.1.map Prod.fst ++ st.2.map Prod.fst).prod = f

private lemma prod_Icc_split_mid {F : Type u} [Field F] (g : ℕ → F[X]) {a b : ℕ} (hab : a < b) :
    ∏ i ∈ Finset.Icc a b, g i =
      (∏ i ∈ Finset.Icc a ((a + b) / 2), g i) *
        (∏ i ∈ Finset.Icc ((a + b) / 2 + 1) b, g i) := by
  have hdisj : Disjoint (Finset.Icc a ((a + b) / 2)) (Finset.Icc ((a + b) / 2 + 1) b) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  rw [← Finset.prod_union hdisj]; congr 1; ext x
  simp only [Finset.mem_Icc, Finset.mem_union]; omega

private lemma dvd_modByMonic_iff_local {R : Type*} [CommRing R] {u p h : R[X]} (huh : u ∣ h) :
    u ∣ p %ₘ h ↔ u ∣ p := by
  refine ⟨fun hup ↦ ?_, fun hup ↦ ?_⟩
  · rw [← Polynomial.modByMonic_add_div p h]; exact dvd_add hup (dvd_mul_of_dvd_left huh _)
  · rw [eq_sub_of_add_eq (Polynomial.modByMonic_add_div p h)]
    exact dvd_sub hup (dvd_mul_of_dvd_left huh _)

private lemma prod_reverse_eq {R : Type*} [CommMonoid R] (us : List R) :
    us.reverse.prod = us.prod := by
  induction us with
  | nil => simp
  | cons a tl ih => simp [List.reverse_cons, List.prod_append, ih, mul_comm]

private lemma splitNodeStep_preserves_inv {F : Type u} [Field F] {g : ℕ → F[X]} {k n : ℕ}
    (intervalEval : F[X] → ℕ → ℕ → F[X])
    (hInt : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ n →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      Associated (intervalEval h a b) ((∏ i ∈ Finset.Icc a b, g i) %ₘ h))
    {r : ℕ} {node : F[X] × ℕ × ℕ} (hnd : ValidNode g k (2 ^ (r + 1)) node)
    (hh_le : node.1.natDegree ≤ n) {nextA : List (F[X] × ℕ × ℕ)} {lvs : List (F[X] × ℕ)}
    {P : F[X]} (hnextA : ∀ x ∈ nextA, ValidNode g k (2 ^ r) x)
    (hlvs : ∀ x ∈ lvs, ValidLeaf g k x)
    (hprod : (nextA.map Prod.fst ++ lvs.map Prod.fst).prod * node.1 = P) :
    let st' := splitNodeStep intervalEval (nextA, lvs) node
    (∀ x ∈ st'.1, ValidNode g k (2 ^ r) x) ∧ (∀ x ∈ st'.2, ValidLeaf g k x) ∧
      (st'.1.map Prod.fst ++ st'.2.map Prod.fst).prod = P := by
  rcases node with ⟨h, a, b⟩
  rcases hnd with ⟨hh_mon, hh_sq, hh_deg, ha1, hab, hbk, hlen, hdvd⟩
  dsimp only [ValidNode, ValidLeaf] at hnextA hlvs ⊢
  dsimp only at hh_mon hh_sq hh_deg hh_le ha1 hab hbk hlen hdvd hprod
  dsimp only [splitNodeStep]
  by_cases hba : b ≤ a
  · obtain rfl : a = b := by omega
    rw [Finset.Icc_self, Finset.prod_singleton] at hdvd
    simp only [le_rfl, ↓reduceIte]
    refine ⟨hnextA, fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hh_mon, hh_sq, hh_deg, ha1, hbk, hdvd⟩
      · exact hlvs x hx
    · simp only [List.map_cons, List.prod_append, List.prod_cons] at hprod ⊢; rw [← hprod]; ring
  · have hab' : a < b := by omega
    set c := (a + b) / 2
    have hac : a ≤ c := by omega
    have hcb : c < b := by omega
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    have hlen1 : c - a + 1 ≤ 2 ^ r := by omega
    have hlen2 : b - (c + 1) + 1 ≤ 2 ^ r := by omega
    have hsplit := prod_Icc_split_mid g hab'
    set p1 := ∏ i ∈ Finset.Icc a c, g i; set p2 := ∏ i ∈ Finset.Icc (c + 1) b, g i
    have hp_assoc := hInt h hh_mon hh_sq hh_deg hh_le a c ha1 hac (hcb.le.trans hbk)
    set p := intervalEval h a c; set hLo := Computability.monicGcd h p
    have hhLo_mon : hLo.Monic := Computability.monic_monicGcd (Or.inl hh_mon.ne_zero)
    have hhLo_dvd_h : hLo ∣ h := Computability.monicGcd_dvd_left h p
    have hhLo_sq : Squarefree hLo := hh_sq.squarefree_of_dvd hhLo_dvd_h
    have hhLo_dvd_p1 : hLo ∣ p1 := (dvd_modByMonic_iff_local hhLo_dvd_h).mp
      (hp_assoc.dvd_iff_dvd_right.mp (Computability.monicGcd_dvd_right h p))
    have hh_div : (h /ₘ hLo) * hLo = h := by
      have hrem := Polynomial.modByMonic_add_div h hLo
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hhLo_mon).mpr hhLo_dvd_h, zero_add] at hrem
      simpa [mul_comm] using hrem
    have hhHi_mon : (h /ₘ hLo).Monic := by
      have hlc : (h /ₘ hLo).leadingCoeff * hLo.leadingCoeff = h.leadingCoeff := by
        rw [← leadingCoeff_mul, hh_div]
      rw [hhLo_mon.leadingCoeff, hh_mon.leadingCoeff, mul_one] at hlc; exact hlc
    have hhHi_dvd_h : h /ₘ hLo ∣ h := ⟨hLo, hh_div.symm⟩
    have hhHi_sq : Squarefree (h /ₘ hLo) := hh_sq.squarefree_of_dvd hhHi_dvd_h
    have hhi_dvd_p2 : h /ₘ hLo ∣ p2 := by
      have hrel : IsRelPrime (h /ₘ hLo) p1 := fun u hu_hi hu_p1 ↦ by
        by_contra hnu
        have hu0 : u ≠ 0 := by rintro rfl; exact hhHi_mon.ne_zero (zero_dvd_iff.mp hu_hi)
        obtain ⟨q, hq_irr, hqu⟩ := WfDvdMonoid.exists_irreducible_factor hnu hu0
        have hqp : q ∣ p := hp_assoc.dvd_iff_dvd_right.mpr
          ((dvd_modByMonic_iff_local ((hqu.trans hu_hi).trans hhHi_dvd_h)).mpr (hqu.trans hu_p1))
        have hq2 : q * q ∣ h := by
          rw [← hh_div]
          exact mul_dvd_mul (hqu.trans hu_hi)
            (Computability.dvd_monicGcd ((hqu.trans hu_hi).trans hhHi_dvd_h) hqp)
        exact hq_irr.not_isUnit (hh_sq q hq2)
      exact hrel.isCoprime.dvd_of_dvd_mul_left (by rw [← hsplit]; exact hhHi_dvd_h.trans hdvd)
    simp only [hba, ↓reduceIte]
    by_cases h1 : hLo = 1
    · simp only [h1, Computability.propBool_true, ↓reduceIte]
      rw [show h /ₘ hLo = h by rw [h1, Polynomial.divByMonic_one]] at hhi_dvd_p2
      refine ⟨fun x hx ↦ ?_, hlvs, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hh_mon, hh_sq, hh_deg, by dsimp; omega, by dsimp; omega, hbk, hlen2, hhi_dvd_p2⟩
        · exact hnextA x hx
      · simp only [List.map_cons, List.prod_append, List.prod_cons] at hprod ⊢; rw [← hprod]; ring
    · have hf1 : Computability.propBool (hLo = 1) = false :=
        (Computability.propBool_eq_false_iff _).mpr h1
      simp only [hf1, Bool.false_eq_true, ↓reduceIte]
      have hhLo_deg : 1 ≤ hLo.natDegree := by
        by_contra hlt
        exact h1 (Polynomial.eq_one_of_monic_natDegree_zero hhLo_mon (by omega))
      by_cases hfull : hLo = h
      · simp only [hfull, Computability.propBool_true, ↓reduceIte]; rw [hfull] at hhLo_dvd_p1
        refine ⟨fun x hx ↦ ?_, hlvs, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨hh_mon, hh_sq, hh_deg, ha1, hac, hcb.le.trans hbk, hlen1, hhLo_dvd_p1⟩
          · exact hnextA x hx
        · simp only [List.map_cons, List.prod_append, List.prod_cons] at hprod ⊢
          rw [← hprod]; ring
      · have hf_full : Computability.propBool (hLo = h) = false :=
          (Computability.propBool_eq_false_iff _).mpr hfull
        simp only [hf_full, Bool.false_eq_true, ↓reduceIte]
        have hhHi_deg : 1 ≤ (h /ₘ hLo).natDegree := by
          have hsum_deg := natDegree_mul hhHi_mon.ne_zero hhLo_mon.ne_zero
          rw [hh_div] at hsum_deg; by_contra hlt
          have hhi1 := Polynomial.eq_one_of_monic_natDegree_zero hhHi_mon (by omega)
          rw [hhi1, one_mul] at hh_div; exact hfull hh_div
        refine ⟨fun x hx ↦ ?_, hlvs, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨hhHi_mon, hhHi_sq, hhHi_deg, by dsimp; omega, by dsimp; omega,
              hbk, hlen2, hhi_dvd_p2⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨hhLo_mon, hhLo_sq, hhLo_deg, ha1, hac, hcb.le.trans hbk, hlen1, hhLo_dvd_p1⟩
            · exact hnextA x hx
        · simp only [List.map_cons, List.prod_append, List.prod_cons] at hprod ⊢
          rw [← hprod, show (h /ₘ hLo) * (hLo * (nextA.map Prod.fst).prod) *
            (lvs.map Prod.fst).prod = (nextA.map Prod.fst).prod * (lvs.map Prod.fst).prod *
              ((h /ₘ hLo) * hLo) by ring, hh_div]

private lemma splitRoundFn_preserves {F : Type u} [Field F] {f : F[X]} {g : ℕ → F[X]} {k : ℕ}
    (intervalEval : F[X] → ℕ → ℕ → F[X])
    (hInt : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      Associated (intervalEval h a b) ((∏ i ∈ Finset.Icc a b, g i) %ₘ h))
    {r : ℕ} {st : List (F[X] × ℕ × ℕ) × List (F[X] × ℕ)}
    (hinv : WorklistInv f g k (2 ^ (r + 1)) st) :
    WorklistInv f g k (2 ^ r) (splitRoundFn intervalEval st) := by
  have hfold : ∀ (xs nA : List (F[X] × ℕ × ℕ)) (lvsCur : List (F[X] × ℕ)),
      (∀ nd ∈ xs, ValidNode g k (2 ^ (r + 1)) nd) → (∀ nd ∈ nA, ValidNode g k (2 ^ r) nd) →
      (∀ lf ∈ lvsCur, ValidLeaf g k lf) →
      (xs.map Prod.fst ++ (nA.map Prod.fst ++ lvsCur.map Prod.fst)).prod = f →
      let res := xs.foldl (splitNodeStep intervalEval) (nA, lvsCur)
      (∀ nd ∈ res.1, ValidNode g k (2 ^ r) nd) ∧ (∀ lf ∈ res.2, ValidLeaf g k lf) ∧
        (res.1.map Prod.fst ++ res.2.map Prod.fst).prod = f := by
    intro xs; induction xs with
    | nil => intro nA lvsCur _ hnA hlC hp; exact ⟨hnA, hlC, by simpa using hp⟩
    | cons nd tl ih =>
      intro nA lvsCur hxs hnA hlC hp
      have hnd := hxs nd List.mem_cons_self
      have hnd_deg : nd.1.natDegree ≤ f.natDegree := by
        have hm : ∀ p ∈ nd.1 :: ((tl.map Prod.fst) ++ (nA.map Prod.fst ++ lvsCur.map Prod.fst)),
            p.Monic := fun p hpm ↦ by
          rcases List.mem_cons.mp hpm with rfl | hpm
          · exact hnd.1
          · rcases List.mem_append.mp hpm with hpm | hpm
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hpm
              exact (hxs x (List.mem_cons_of_mem _ hx)).1
            · rcases List.mem_append.mp hpm with hpm | hpm
              · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hpm; exact (hnA x hx).1
              · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hpm; exact (hlC x hx).1
        have hd := (natDegree_list_prod_of_monic hm).2
        simp only [List.map_cons, List.prod_cons, List.sum_cons, List.cons_append] at hd hp
        rw [hp] at hd; omega
      have hstep := splitNodeStep_preserves_inv intervalEval hInt hnd hnd_deg
        hnA hlC (P := (nA.map Prod.fst ++ lvsCur.map Prod.fst).prod * nd.1) rfl
      set st1 := splitNodeStep intervalEval (nA, lvsCur) nd
      refine ih st1.1 st1.2 (fun x hx ↦ hxs x (List.mem_cons_of_mem _ hx)) hstep.1 hstep.2.1 ?_
      rw [List.prod_append, hstep.2.2]
      rw [List.map_cons, List.cons_append, List.prod_cons, List.prod_append] at hp
      rw [← hp, List.prod_append]; ring
  obtain ⟨hact, hlvs, hprod⟩ := hinv
  obtain ⟨hnA, hlC, hp⟩ := hfold st.1 [] st.2 hact (fun _ h ↦ by simp at h) hlvs
    (by simpa using hprod)
  refine ⟨fun x hx ↦ hnA x (List.mem_reverse.mp hx), hlC, ?_⟩
  dsimp only [splitRoundFn]
  rw [List.prod_append, List.map_reverse, prod_reverse_eq]; simpa [List.prod_append] using hp

private lemma worklist_split_props {F : Type u} [Field F] {f : F[X]} {g : ℕ → F[X]} {k : ℕ}
    (hf_mon : f.Monic) (hf_sq : Squarefree f) (hn : 1 ≤ f.natDegree) (hk : 1 ≤ k)
    (hf_dvd : f ∣ ∏ i ∈ Finset.Icc 1 k, g i)
    (intervalEval : F[X] → ℕ → ℕ → F[X])
    (hInt : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      Associated (intervalEval h a b) ((∏ i ∈ Finset.Icc a b, g i) %ₘ h)) :
    let R := Nat.clog 2 k + 1
    let fin := Computability.natIterVal R ([(f, (1, k))], ([] : List (F[X] × ℕ)))
      (fun _ st ↦ splitRoundFn intervalEval st)
    fin.1 = [] ∧ (∀ lf ∈ fin.2.reverse, ValidLeaf g k lf) ∧
      (fin.2.reverse.map Prod.fst).prod = f ∧ fin.2.reverse.length ≤ f.natDegree ∧
      (fin.2.reverse.map (fun lf ↦ lf.1.natDegree)).sum = f.natDegree := by
  have hk_pow : k ≤ 2 ^ Nat.clog 2 k := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  have h0 : WorklistInv f g k (2 ^ Nat.clog 2 k) ([(f, (1, k))], []) :=
    ⟨fun nd hnd ↦ by
      rw [List.mem_singleton.mp hnd]
      exact ⟨hf_mon, hf_sq, hn, le_rfl, hk, le_rfl, by dsimp; omega, hf_dvd⟩,
      fun _ h ↦ by simp at h, by simp⟩
  have hiter : ∀ j ≤ Nat.clog 2 k, WorklistInv f g k (2 ^ (Nat.clog 2 k - j))
      (Computability.natIterVal j ([(f, (1, k))], ([] : List (F[X] × ℕ)))
        (fun _ st ↦ splitRoundFn intervalEval st)) := by
    intro j; induction j with
    | zero => intro _; simpa using h0
    | succ j ih =>
      intro hj; have hij := ih (by omega)
      rw [show Nat.clog 2 k - j = (Nat.clog 2 k - (j + 1)) + 1 by omega] at hij
      exact splitRoundFn_preserves intervalEval hInt hij
  have hmid := hiter (Nat.clog 2 k) le_rfl
  rw [Nat.sub_self, pow_zero] at hmid
  set mid := Computability.natIterVal (Nat.clog 2 k)
    ([(f, (1, k))], ([] : List (F[X] × ℕ))) (fun _ st ↦ splitRoundFn intervalEval st)
  have hflush : ∀ (xs : List (F[X] × ℕ × ℕ)) (lvsCur : List (F[X] × ℕ)),
      (∀ nd ∈ xs, ValidNode g k 1 nd) → (∀ lf ∈ lvsCur, ValidLeaf g k lf) →
      (xs.map Prod.fst ++ lvsCur.map Prod.fst).prod = f →
      let res := xs.foldl (splitNodeStep intervalEval) ([], lvsCur)
      res.1 = [] ∧ (∀ lf ∈ res.2, ValidLeaf g k lf) ∧ (res.2.map Prod.fst).prod = f := by
    intro xs; induction xs with
    | nil => intro lvsCur _ hlC hp; exact ⟨rfl, hlC, by simpa using hp⟩
    | cons nd tl ih =>
      intro lvsCur hxs hlC hp; rcases nd with ⟨h, a, b⟩
      rcases hxs (h, a, b) List.mem_cons_self with ⟨hh_m, hh_s, hh_d, ha1, hab, hbk, hl1, hd⟩
      dsimp only at hh_m hh_s hh_d ha1 hab hbk hl1 hd
      obtain rfl : a = b := by omega
      rw [Finset.Icc_self, Finset.prod_singleton] at hd
      have hs : splitNodeStep intervalEval ([], lvsCur) (h, a, a) = ([], (h, a) :: lvsCur) := by
        dsimp only [splitNodeStep]; simp
      rw [List.foldl_cons, hs]
      refine ih ((h, a) :: lvsCur) (fun x hx ↦ hxs x (List.mem_cons_of_mem _ hx)) (fun x hx ↦ ?_) ?_
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hh_m, hh_s, hh_d, ha1, hbk, hd⟩
        · exact hlC x hx
      · simp only [List.map_cons, List.prod_cons, List.prod_append] at hp ⊢; rw [← hp]; ring
  obtain ⟨hact, hlvs, hprod⟩ := hmid
  obtain ⟨hfl_act, hfl_lvs, hfl_prod⟩ := hflush mid.1 mid.2 hact hlvs hprod
  set fin := Computability.natIterVal (Nat.clog 2 k + 1)
    ([(f, (1, k))], ([] : List (F[X] × ℕ))) (fun _ st ↦ splitRoundFn intervalEval st)
  have hempty : fin.1 = [] := by
    change (splitRoundFn intervalEval mid).1 = _; simp [splitRoundFn, hfl_act]
  have hlvs_rev : ∀ lf ∈ fin.2.reverse, ValidLeaf g k lf := fun lf hlf ↦
    hfl_lvs lf (List.mem_reverse.mp hlf)
  have hprod_rev : (fin.2.reverse.map Prod.fst).prod = f := by
    rw [List.map_reverse, prod_reverse_eq]; exact hfl_prod
  have hdeg_sum : (fin.2.reverse.map (fun lf ↦ lf.1.natDegree)).sum = f.natDegree := by
    have h1 := (natDegree_list_prod_of_monic fun p hp ↦ by
      obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hp; exact (hlvs_rev lf hlf).1).2
    rw [hprod_rev, List.map_map] at h1; exact h1.symm
  have hlen_le : fin.2.reverse.length ≤ f.natDegree := by
    have hsum_ge : ∀ xs : List (F[X] × ℕ), (∀ lf ∈ xs, 1 ≤ lf.1.natDegree) →
        xs.length ≤ (xs.map (fun lf ↦ lf.1.natDegree)).sum := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons x tl ih =>
        intro hxs; have := hxs x List.mem_cons_self
        have := ih fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact (hsum_ge _ fun lf hlf ↦ (hlvs_rev lf hlf).2.2.1).trans hdeg_sum.le
  exact ⟨hempty, hlvs_rev, hprod_rev, hlen_le, hdeg_sum⟩

private lemma deg_of_associated {R : Type*} [CommRing R] [IsDomain R] {p q : R[X]}
    (ha : Associated p q) : p.natDegree = q.natDegree := by
  by_cases hp : p = 0
  · rw [hp, ha.eq_zero_iff.mp hp]
  · have hq : q ≠ 0 := fun hq ↦ hp (ha.eq_zero_iff.mpr hq)
    exact le_antisymm (natDegree_le_of_dvd ha.dvd hq) (natDegree_le_of_dvd ha.symm.dvd hp)

private lemma fastIntOpCost_add_two_le (a b k : ℕ) (ha : a ≤ k) (hb : b ≤ k) :
    Computability.fastIntOpCost (a + b) 2 ≤ 16 * (Computability.bitLen k + 1) ^ 2 := by
  set L := max (Computability.bitLen (a + b)) (Computability.bitLen 2)
  have h2 : Computability.bitLen 2 = 2 := by rw [Computability.bitLen_def]; decide
  have hab : Computability.bitLen (a + b) ≤ 2 * Computability.bitLen k :=
    (Computability.bitLen_mono (by omega : a + b ≤ 2 * k)).trans (bitLen_two_mul_le k)
  have hk_pos : 1 ≤ Computability.bitLen k := Computability.bitLen_pos k
  have hL : L ≤ 2 * (Computability.bitLen k + 1) := max_le (by omega) (by omega)
  have hL_pos : 1 ≤ L := lt_of_lt_of_le (Computability.bitLen_pos 2) (le_max_right _ _)
  calc Computability.fastIntOpCost (a + b) 2
      = L * (Computability.bitLen L) ^ 2 := Computability.fastIntOpCost_def (a + b) 2
    _ ≤ L * (4 * L) := Nat.mul_le_mul_left L (sq_bitLen_le_four_mul hL_pos)
    _ = 4 * L ^ 2 := by ring
    _ ≤ 4 * (2 * (Computability.bitLen k + 1)) ^ 2 :=
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hL 2)
    _ = 16 * (Computability.bitLen k + 1) ^ 2 := by ring

private lemma splitNodeStepExpr_bitCost_branch {F : Type u} [Field F]
    (mc : ℕ → ℕ → ℕ)
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    (nextA : Computability.ValTy.Sem F (.list (.prod .poly (.prod .nat .nat))))
    (lvs : Computability.ValTy.Sem F (.list (.prod .poly .nat)))
    (h : F[X]) (a b c : ℕ) (U Q cInt : ℕ) (p hLo : F[X])
    (hp_eq : intervalProg.eval F (h, (a, c)) = p)
    (hc_int : Computability.bitCostExpr F mc
      (intervalProg.expr (h, (ULift.up a, ULift.up c))) = cInt)
    (hhLo_eq : Computability.monicGcd h p = hLo) (hcard_q : Computability.bitLen (Nat.card F) = Q)
    (hc_eq : (a + b) / 2 = c) (hU : 4 ≤ U)
    (hmx : max (Computability.bitLen a) (Computability.bitLen b) ≤ U)
    (hfi : Computability.fastIntOpCost (a + b) 2 ≤ 16 * U) (hc_u : cInt ≤ U)
    (hgcd : Computability.fastPolyOpCost (max (Computability.degSize h)
      (Computability.degSize p)) Q ≤ 8 * U)
    (hQ : Q ≤ U)
    (heq1 : max (Computability.degSize hLo) (Computability.degSize (1 : F[X])) * Q ≤ 2 * U)
    (heq2 : max (Computability.degSize hLo) (Computability.degSize h) * Q ≤ 2 * U)
    (hdiv : Computability.fastPolyOpCost (max (Computability.degSize h)
      (Computability.degSize hLo)) Q ≤ 8 * U)
    (hc1 : max (Computability.bitLen c) (Computability.bitLen 1) ≤ U) :
    Computability.bitCostExpr F mc
      (splitBranchExpr intervalProg nextA lvs h (ULift.up a) (ULift.up b)) ≤ 44 * U := by
  have h2_bit : Computability.bitLen 2 = 2 := by rw [Computability.bitLen_def]; decide
  have hev_int : Computability.evalExpr F
      (intervalProg.expr (h, (ULift.up a, ULift.up c))) = p :=
    hp_eq ▸ evalExpr_prog intervalProg (R := F) (β := F[X]) (h, (a, c))
  dsimp only [splitBranchExpr]
  rw [bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd,
    bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
    bitCostExpr_letBind, bitCostExpr_natDiv, evalExpr_natDiv]
  dsimp only
  rw [hc_eq, bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind, hc_int, hev_int,
    bitCostExpr_letBind, bitCostExpr_polyMonicGcd, evalExpr_polyMonicGcd,
    hhLo_eq,
    bitCostExpr_letBind, bitCostExpr_polyOne, evalExpr_polyOne,
    bitCostExpr_letBind, bitCostExpr_polyEq, evalExpr_polyEq, bitCostExpr_ite, hcard_q, h2_bit]
  set mx := max (Computability.bitLen a) (Computability.bitLen b)
  set fi := Computability.fastIntOpCost (a + b) 2
  set fpGcd :=
    Computability.fastPolyOpCost (max (Computability.degSize h) (Computability.degSize p)) Q
  set eq1 := max (Computability.degSize hLo) (Computability.degSize (1 : F[X])) * Q
  set eq2 := max (Computability.degSize hLo) (Computability.degSize h) * Q
  set fpDiv :=
    Computability.fastPolyOpCost (max (Computability.degSize h) (Computability.degSize hLo)) Q
  set c1m := max (Computability.bitLen c) (Computability.bitLen 1)
  by_cases h1 : hLo = 1
  · have ht1 : (ULift.up.{u} (Computability.propBool (hLo = 1))).down = true :=
      (Computability.propBool_eq_true_iff _).mpr h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true ht1),
      bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd,
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
      bitCostExpr_letBind, bitCostExpr_cons, evalExpr_cons, bitCostExpr_pair]
    dsimp only; rw [Computability.bitLen_one]
    have hmx' : max (Computability.bitLen a) (Computability.bitLen b) ≤ U := hmx
    have hc1' : max (Computability.bitLen c) 1 ≤ U := by
      rw [← Computability.bitLen_one]; exact hc1
    omega
  · have hf1 : ¬ ((ULift.up.{u} (Computability.propBool (hLo = 1))).down = true) := by
      simpa [Computability.propBool_eq_true_iff] using h1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hf1),
      bitCostExpr_letBind, bitCostExpr_polyEq, evalExpr_polyEq, bitCostExpr_ite, hcard_q]
    by_cases hfull : hLo = h
    · have ht2 : (ULift.up.{u} (Computability.propBool (hLo = h))).down = true :=
        (Computability.propBool_eq_true_iff _).mpr hfull
      rw [ite_eq_left_of_eq_true _ _ (eq_true ht2),
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
        bitCostExpr_letBind, bitCostExpr_cons, evalExpr_cons, bitCostExpr_pair]
      omega
    · have hf2 : ¬ ((ULift.up.{u} (Computability.propBool (hLo = h))).down = true) := by
        simpa [Computability.propBool_eq_true_iff] using hfull
      rw [ite_eq_right_of_eq_false _ _ (eq_false hf2),
        bitCostExpr_letBind, bitCostExpr_polyDivByMonic, evalExpr_polyDivByMonic,
        bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
        bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
        bitCostExpr_letBind, bitCostExpr_cons, evalExpr_cons,
        bitCostExpr_letBind, bitCostExpr_cons, evalExpr_cons, bitCostExpr_pair]
      dsimp only; rw [hcard_q, Computability.bitLen_one]
      have hc1' : max (Computability.bitLen c) 1 ≤ U := by
        rw [← Computability.bitLen_one]; exact hc1
      omega

private lemma splitNodeStepExpr_bitCost {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (g : ℕ → F[X])
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    {k B n : ℕ} (hB : 1 ≤ B)
    (hIntEval : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ n →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      Associated (intervalProg.eval F (h, (a, b))) ((∏ i ∈ Finset.Icc a b, g i) %ₘ h))
    (hIntCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ n →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      intervalProg.bitCost F mc (h, (a, b)) ≤ h.natDegree * B)
    (nd : F[X] × ℕ × ℕ) (st : List (F[X] × ℕ × ℕ) × List (F[X] × ℕ))
    (hnd : ValidNode g k (2 ^ (Nat.clog 2 k + 1)) nd) (hh_le : nd.1.natDegree ≤ n) :
    Computability.bitCostExpr F mc
      (splitNodeStepExpr intervalProg (st.1.map (fun x ↦ (x.1, (ULift.up x.2.1, ULift.up x.2.2))),
        st.2.map (fun x ↦ (x.1, ULift.up x.2)))
        (nd.1, (ULift.up nd.2.1, ULift.up nd.2.2))) ≤
      48 * (nd.1.natDegree * ((Computability.bitLen k + 1) ^ 2 *
        max B ((Computability.bitLen n) ^ 2 * (Computability.bitLen (Fintype.card F)) ^ 2))) := by
  set qBits := Computability.bitLen (Fintype.card F)
  have hcard_q : Computability.bitLen (Nat.card F) = qBits := by
    simp [qBits, Nat.card_eq_fintype_card]
  have hq_pos : 1 ≤ qBits := Computability.bitLen_pos _
  have hbn_pos : 1 ≤ Computability.bitLen n := Computability.bitLen_pos n
  set Z := max B ((Computability.bitLen n) ^ 2 * qBits ^ 2)
  have hZ_pos : 1 ≤ Z := hB.trans (le_max_left _ _)
  have hB_le_Z : B ≤ Z := le_max_left _ _
  have hlog2_le_Z : (Computability.bitLen n) ^ 2 * qBits ^ 2 ≤ Z := le_max_right _ _
  set K1 := Computability.bitLen k + 1; set StepU := K1 ^ 2 * Z
  have hk_pos : 1 ≤ Computability.bitLen k := Computability.bitLen_pos k
  have hK1_ge2 : 2 ≤ K1 := by omega
  have hStepU_ge4 : 4 ≤ StepU :=
    (by nlinarith : 4 ≤ K1 ^ 2).trans (Nat.le_mul_of_pos_right _ hZ_pos)
  have hZ_StepU : Z ≤ StepU := Nat.le_mul_of_pos_left Z (pow_pos (by omega : 0 < K1) 2)
  have hK1_StepU : K1 ≤ StepU :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) K1).trans (Nat.le_mul_of_pos_right _ hZ_pos)
  have hK1_sq_StepU : K1 ^ 2 ≤ StepU := Nat.le_mul_of_pos_right _ hZ_pos
  rcases nd with ⟨h, a, b⟩
  rcases hnd with ⟨hh_mon, hh_sq, hh_deg, ha1, hab, hbk, _, _⟩
  dsimp only at hh_mon hh_sq hh_deg ha1 hab hbk hh_le
  set U := h.natDegree * StepU
  have hba_b : Computability.bitLen b ≤ K1 := (Computability.bitLen_mono hbk).trans (by omega)
  have ha_b : Computability.bitLen a ≤ K1 :=
    (Computability.bitLen_mono (hab.trans hbk)).trans (by omega)
  have hU_ge4 : 4 ≤ U := hStepU_ge4.trans (Nat.le_mul_of_pos_left StepU hh_deg)
  have hK1_hU : K1 ≤ U := hK1_StepU.trans (Nat.le_mul_of_pos_left StepU hh_deg)
  have hZ_hU : Z ≤ U := hZ_StepU.trans (Nat.le_mul_of_pos_left StepU hh_deg)
  have hq_Z : qBits ≤ Z := (Nat.le_self_pow (by decide : 2 ≠ 0) qBits).trans <|
    (Nat.le_mul_of_pos_left _ (pow_pos hbn_pos 2)).trans hlog2_le_Z
  have hq_hU : qBits ≤ U := hq_Z.trans hZ_hU
  dsimp only [splitNodeStepExpr]
  rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_natLe, evalExpr_natLe, bitCostExpr_ite]
  dsimp only
  set mx_ba := max (Computability.bitLen b) (Computability.bitLen a)
  have hmx_ba : mx_ba ≤ U := (max_le hba_b ha_b).trans hK1_hU
  by_cases hba : b ≤ a
  · have htrue_le : (ULift.up.{u} (decide (b ≤ a))).down = true := decide_eq_true hba
    rw [ite_eq_left_of_eq_true _ _ (eq_true htrue_le),
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
      bitCostExpr_letBind, bitCostExpr_cons, evalExpr_cons, bitCostExpr_pair]
    change 1 + (1 + (1 + (1 + (1 + (1 + (mx_ba + (1 + (1 + (1 + 1))))))))) ≤ 48 * U
    omega
  · have hab' : a < b := by omega
    let c := (a + b) / 2
    have hac : a ≤ c := by omega
    have hcb : c < b := by omega
    have hc_b : Computability.bitLen c ≤ K1 :=
      (Computability.bitLen_mono (hcb.le.trans hbk)).trans (by omega)
    have hfi : Computability.fastIntOpCost (a + b) 2 ≤ 16 * U :=
      (fastIntOpCost_add_two_le a b k (hab.trans hbk) hbk).trans
        (Nat.mul_le_mul_left 16 (hK1_sq_StepU.trans (Nat.le_mul_of_pos_left StepU hh_deg)))
    have hc_int_u : intervalProg.bitCost F mc (h, (a, c)) ≤ U :=
      (hIntCost h hh_mon hh_sq hh_deg hh_le a c ha1 hac (hcb.le.trans hbk)).trans
        (Nat.mul_le_mul_left _ (hB_le_Z.trans hZ_StepU))
    have hp_deg : (intervalProg.eval F (h, (a, c))).natDegree ≤ h.natDegree := by
      have hassoc := hIntEval h hh_mon hh_sq hh_deg hh_le a c ha1 hac (hcb.le.trans hbk)
      by_cases hrem0 : (∏ i ∈ Finset.Icc a c, g i) %ₘ h = 0
      · rw [hrem0, associated_zero_iff_eq_zero] at hassoc; rw [hassoc]; simp
      · rw [deg_of_associated hassoc]
        exact (natDegree_lt_natDegree hrem0 (degree_modByMonic_lt _ hh_mon)).le
    have hhLo_deg : (Computability.monicGcd h (intervalProg.eval F (h, (a, c)))).natDegree ≤
        h.natDegree :=
      natDegree_le_of_dvd (Computability.monicGcd_dvd_left _ _) hh_mon.ne_zero
    have hfast_h : ∀ D : ℕ, D ≤ h.natDegree + 1 →
        Computability.fastPolyOpCost D qBits ≤ 8 * U := fun D hD ↦ by
      have hDh : D ≤ 2 * h.natDegree := by omega
      have hbD := (Computability.bitLen_mono hDh).trans (bitLen_two_mul_le h.natDegree)
      have hbn_h : Computability.bitLen h.natDegree ≤ Computability.bitLen n :=
        Computability.bitLen_mono hh_le
      calc Computability.fastPolyOpCost D qBits
          ≤ (2 * h.natDegree) * (2 * Computability.bitLen h.natDegree) ^ 2 * qBits ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hDh (Nat.pow_le_pow_left hbD 2))
        _ = 8 * h.natDegree * ((Computability.bitLen h.natDegree) ^ 2 * qBits ^ 2) := by ring
        _ ≤ 8 * h.natDegree * Z := Nat.mul_le_mul_left _
            ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbn_h 2)).trans hlog2_le_Z)
        _ ≤ 8 * U := by
            rw [mul_assoc 8 h.natDegree Z]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZ_StepU)
    have hgcd_c := hfast_h (max (Computability.degSize h)
      (Computability.degSize (intervalProg.eval F (h, (a, c)))))
      (by simp only [Computability.degSize_def]; omega)
    have hdiv_c := hfast_h (max (Computability.degSize h)
      (Computability.degSize (Computability.monicGcd h (intervalProg.eval F (h, (a, c))))))
      (by simp only [Computability.degSize_def]; omega)
    have heq1_c : max (Computability.degSize (Computability.monicGcd h
        (intervalProg.eval F (h, (a, c))))) (Computability.degSize (1 : F[X])) * qBits ≤ 2 * U := by
      have h1d : max (Computability.degSize (Computability.monicGcd h
          (intervalProg.eval F (h, (a, c))))) (Computability.degSize (1 : F[X])) ≤
          2 * h.natDegree := by simp only [Computability.degSize_def, natDegree_one]; omega
      exact (Nat.mul_le_mul h1d hq_Z).trans <| by
        rw [mul_assoc 2 h.natDegree Z]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZ_StepU)
    have heq2_c : max (Computability.degSize (Computability.monicGcd h
        (intervalProg.eval F (h, (a, c))))) (Computability.degSize h) * qBits ≤ 2 * U := by
      have h2d : max (Computability.degSize (Computability.monicGcd h
          (intervalProg.eval F (h, (a, c))))) (Computability.degSize h) ≤ 2 * h.natDegree := by
        simp only [Computability.degSize_def]; omega
      exact (Nat.mul_le_mul h2d hq_Z).trans <| by
        rw [mul_assoc 2 h.natDegree Z]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZ_StepU)
    have hc1_len : max (Computability.bitLen c) (Computability.bitLen 1) ≤ U :=
      (max_le hc_b (by simp; omega)).trans hK1_hU
    have hmx_ab : max (Computability.bitLen a) (Computability.bitLen b) ≤ U :=
      (max_le ha_b hba_b).trans hK1_hU
    have hfalse_le : ¬ ((ULift.up.{u} (decide (b ≤ a))).down = true) := by simp [hba]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse_le)]
    have hbranch := splitNodeStepExpr_bitCost_branch mc intervalProg
      (st.1.map (fun x ↦ (x.1, (ULift.up x.2.1, ULift.up x.2.2))))
      (st.2.map (fun x ↦ (x.1, ULift.up x.2))) h a b c U qBits
      (intervalProg.bitCost F mc (h, (a, c))) (intervalProg.eval F (h, (a, c)))
      (Computability.monicGcd h (intervalProg.eval F (h, (a, c))))
      rfl (bitCostExpr_prog mc intervalProg (R := F) (h, (a, c))) rfl hcard_q rfl
      hU_ge4 hmx_ab hfi hc_int_u hgcd_c hq_hU heq1_c heq2_c hdiv_c hc1_len
    set cBr := Computability.bitCostExpr F mc
      (splitBranchExpr intervalProg
        (st.1.map (fun x ↦ (x.1, (ULift.up x.2.1, ULift.up x.2.2))))
        (st.2.map (fun x ↦ (x.1, ULift.up x.2))) h (ULift.up a) (ULift.up b))
    change 1 + (1 + (1 + (1 + (1 + (1 + (mx_ba + (1 + cBr))))))) ≤ 48 * U
    omega

private lemma splitRound_eval {F : Type u} [Field F]
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly) :
    let intervalEval : F[X] → ℕ → ℕ → F[X] := fun h a b ↦ intervalProg.eval F (h, (a, b))
    let toSemNode : (F[X] × ℕ × ℕ) → Computability.ValTy.Sem F (.prod .poly (.prod .nat .nat)) :=
      fun nd ↦ (nd.1, (ULift.up nd.2.1, ULift.up nd.2.2))
    let toSemLeaf : (F[X] × ℕ) → Computability.ValTy.Sem F (.prod .poly .nat) :=
      fun lf ↦ (lf.1, ULift.up lf.2)
    let toSemSt : (List (F[X] × ℕ × ℕ) × List (F[X] × ℕ)) →
        Computability.ValTy.Sem F (.prod (.list (.prod .poly (.prod .nat .nat)))
          (.list (.prod .poly .nat))) :=
      fun st ↦ (st.1.map toSemNode, st.2.map toSemLeaf)
    (∀ (xs : List (F[X] × ℕ × ℕ)) (st : List (F[X] × ℕ × ℕ) × List (F[X] × ℕ)),
      Computability.evalExpr F (.listFoldl (a := .prod .poly (.prod .nat .nat))
        (xs.map toSemNode) (toSemSt st) (splitNodeStepExpr intervalProg)) =
        toSemSt (xs.foldl (splitNodeStep intervalEval) st)) ∧
    (∀ st : List (F[X] × ℕ × ℕ) × List (F[X] × ℕ),
      Computability.evalExpr F (splitRoundExpr intervalProg (toSemSt st)) =
        toSemSt (splitRoundFn intervalEval st)) := by
  intro intervalEval toSemNode toSemLeaf toSemSt
  have hstep : ∀ (st : List (F[X] × ℕ × ℕ) × List (F[X] × ℕ)) (nd : F[X] × ℕ × ℕ),
      Computability.evalExpr F (splitNodeStepExpr intervalProg (toSemSt st) (toSemNode nd)) =
        toSemSt (splitNodeStep intervalEval st nd) := by
    intro ⟨nextA, lvs⟩ ⟨h, a, b⟩
    have hev_int : Computability.evalExpr F (intervalProg.expr (h, (ULift.up a,
        ULift.up ((a + b) / 2)))) = intervalEval h a ((a + b) / 2) :=
      evalExpr_prog intervalProg (R := F) (β := F[X]) (h, (a, (a + b) / 2))
    dsimp only [splitNodeStepExpr, splitBranchExpr, splitNodeStep, toSemSt, toSemNode, toSemLeaf]
    rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_natLe, evalExpr_ite]
    dsimp only
    by_cases hba : b ≤ a
    · simp [hba]
    · simp only [hba, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [evalExpr_letBind, evalExpr_natAdd, evalExpr_letBind, evalExpr_natLit,
        evalExpr_letBind, evalExpr_natDiv, evalExpr_letBind, evalExpr_pair,
        evalExpr_letBind, evalExpr_pair, evalExpr_letBind]
      dsimp only
      rw [hev_int, evalExpr_letBind, evalExpr_polyMonicGcd,
        evalExpr_letBind, evalExpr_polyOne, evalExpr_letBind, evalExpr_polyEq, evalExpr_ite]
      by_cases h1 : Computability.monicGcd h (intervalEval h a ((a + b) / 2)) = 1
      · simp [h1]
      · have hf1 := (Computability.propBool_eq_false_iff _).mpr h1
        simp only [hf1, Bool.false_eq_true, ↓reduceIte]
        rw [evalExpr_letBind, evalExpr_polyEq, evalExpr_ite]
        by_cases hfull : Computability.monicGcd h (intervalEval h a ((a + b) / 2)) = h
        · simp [hfull]
        · have hf_full := (Computability.propBool_eq_false_iff _).mpr hfull
          simp [hf_full]
  have hfold : ∀ (xs : List (F[X] × ℕ × ℕ)) (st : List (F[X] × ℕ × ℕ) × List (F[X] × ℕ)),
      Computability.evalExpr F (.listFoldl (a := .prod .poly (.prod .nat .nat))
        (xs.map toSemNode) (toSemSt st) (splitNodeStepExpr intervalProg)) =
        toSemSt (xs.foldl (splitNodeStep intervalEval) st) := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons nd tl ih =>
      intro st
      rw [List.map_cons, evalExpr_listFoldl, List.foldl_cons, hstep, ← evalExpr_listFoldl, ih]
      rfl
  refine ⟨hfold, fun ⟨act, lvs⟩ ↦ ?_⟩
  dsimp only [splitRoundExpr, splitRoundFn, toSemSt]
  rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
    evalExpr_letBind, evalExpr_nil, evalExpr_letBind, evalExpr_pair, evalExpr_letBind]
  rw [show ([], lvs.map toSemLeaf) = toSemSt ([], lvs) from rfl, hfold act ([], lvs),
    evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
    evalExpr_letBind, evalExpr_listReverse, evalExpr_pair]
  dsimp only [toSemSt]; simp [List.map_reverse]

private lemma splitRoundExpr_bitCost {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (g : ℕ → F[X])
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    {k B : ℕ} (hB : 1 ≤ B) {f : F[X]} (hn : 1 ≤ f.natDegree)
    (hIntEval : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      Associated (intervalProg.eval F (h, (a, b))) ((∏ i ∈ Finset.Icc a b, g i) %ₘ h))
    (hIntCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      intervalProg.bitCost F mc (h, (a, b)) ≤ h.natDegree * B)
    {r : ℕ} (st : List (F[X] × ℕ × ℕ) × List (F[X] × ℕ))
    (hinv : WorklistInv f g k (2 ^ (r + 1)) st) (hr : r ≤ Nat.clog 2 k) :
    let toSemNode : (F[X] × ℕ × ℕ) → Computability.ValTy.Sem F (.prod .poly (.prod .nat .nat)) :=
      fun nd ↦ (nd.1, (ULift.up nd.2.1, ULift.up nd.2.2))
    let toSemLeaf : (F[X] × ℕ) → Computability.ValTy.Sem F (.prod .poly .nat) :=
      fun lf ↦ (lf.1, ULift.up lf.2)
    Computability.bitCostExpr F mc (splitRoundExpr intervalProg
        (st.1.map toSemNode, st.2.map toSemLeaf)) ≤
      54 * f.natDegree * (Computability.bitLen k + 1) ^ 2 *
        max B ((Computability.bitLen f.natDegree) ^ 2 *
          (Computability.bitLen (Fintype.card F)) ^ 2) := by
  intro toSemNode toSemLeaf
  set n := f.natDegree; set qBits := Computability.bitLen (Fintype.card F)
  set Z := max B ((Computability.bitLen n) ^ 2 * qBits ^ 2)
  have hZ_pos : 1 ≤ Z := hB.trans (le_max_left _ _)
  set K1 := Computability.bitLen k + 1; set StepU := K1 ^ 2 * Z
  have hk_pos : 1 ≤ Computability.bitLen k := Computability.bitLen_pos k
  have hK1_ge2 : 2 ≤ K1 := by omega
  have hStepU_ge4 : 4 ≤ StepU :=
    (by nlinarith : 4 ≤ K1 ^ 2).trans (Nat.le_mul_of_pos_right _ hZ_pos)
  rcases st with ⟨act, lvs⟩; rcases hinv with ⟨hact, hlvs, hprod⟩
  let intervalEval : F[X] → ℕ → ℕ → F[X] := fun h a b ↦ intervalProg.eval F (h, (a, b))
  have hr_le : 2 ^ (r + 1) ≤ 2 ^ (Nat.clog 2 k + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hact_sum : (act.map fun nd ↦ nd.1.natDegree).sum ≤ n := by
    have hm1 : ∀ p ∈ act.map Prod.fst, p.Monic := fun p hp ↦ by
      obtain ⟨nd, hnd, rfl⟩ := List.mem_map.mp hp; exact (hact nd hnd).1
    have hm2 : ∀ p ∈ lvs.map Prod.fst, p.Monic := fun p hp ↦ by
      obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hp; exact (hlvs lf hlf).1
    have hd_prod := (natDegree_list_prod_of_monic
      (L := act.map Prod.fst ++ lvs.map Prod.fst) fun p hp ↦ by
        rcases List.mem_append.mp hp with hp | hp
        · exact hm1 p hp
        · exact hm2 p hp).2
    rw [hprod, List.map_append, List.sum_append, List.map_map] at hd_prod
    have heq : (act.map (Polynomial.natDegree ∘ Prod.fst)).sum =
        (act.map fun nd ↦ nd.1.natDegree).sum := by rfl
    omega
  have hact_le_n : ∀ nd ∈ act, nd.1.natDegree ≤ n := fun nd hnd ↦
    (List.le_sum_of_mem (List.mem_map_of_mem (f := fun x ↦ x.1.natDegree) hnd)).trans hact_sum
  let wSem : Computability.ValTy.Sem F (.prod .poly (.prod .nat .nat)) → ℕ := fun x ↦ x.1.natDegree
  have hfold_w := listFoldl_weighted_bitCost_le (R := F) mc
    (xs := act.map toSemNode) (M := 48 * StepU) wSem ([], lvs.map toSemLeaf)
    (splitNodeStepExpr intervalProg) (fun _ ↦ True) trivial
    (fun acc _ x hx ↦ by
      obtain ⟨nd, hnd, rfl⟩ := List.mem_map.mp hx
      let stAcc : List (F[X] × ℕ × ℕ) × List (F[X] × ℕ) :=
        (acc.1.map (fun q ↦ (q.1, (q.2.1.down, q.2.2.down))),
         acc.2.map (fun q ↦ (q.1, q.2.down)))
      have hacc_eq : acc = (stAcc.1.map toSemNode, stAcc.2.map toSemLeaf) := by
        rcases acc with ⟨a1, a2⟩
        dsimp [stAcc, toSemNode, toSemLeaf]; ext1 <;> simp [Function.comp_def]
      rcases hact nd hnd with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨h3, trivial, ?_⟩; rw [hacc_eq]
      have hsc := splitNodeStepExpr_bitCost mc g intervalProg hB hIntEval hIntCost nd stAcc
        ⟨h1, h2, h3, h4, h5, h6, h7.trans hr_le, h8⟩ (hact_le_n nd hnd)
      dsimp only [toSemNode, toSemLeaf, stAcc] at hsc ⊢
      simp only [List.map_map, Function.comp_def, ULift.up_down]
      exact hsc.trans_eq (by dsimp [wSem, StepU, K1, Z, qBits]; ring))
  have hw_sum : ((act.map toSemNode).map wSem).sum ≤ n := by rw [List.map_map]; exact hact_sum
  have hnext_len : (act.foldl (splitNodeStep intervalEval) ([], lvs)).1.length ≤ 2 * n := by
    have hsum_ge : ∀ xs : List (F[X] × ℕ × ℕ), (∀ nd ∈ xs, 1 ≤ nd.1.natDegree) →
        xs.length ≤ (xs.map fun nd ↦ nd.1.natDegree).sum := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons x tl ih =>
        intro hxs; have := hxs x List.mem_cons_self
        have := ih fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    have hact_len : act.length ≤ n :=
      (hsum_ge act fun nd hnd ↦ (hact nd hnd).2.2.1).trans hact_sum
    have hfl_len : ∀ (xs : List (F[X] × ℕ × ℕ)) (st : List (F[X] × ℕ × ℕ) × List (F[X] × ℕ)),
        (xs.foldl (splitNodeStep intervalEval) st).1.length ≤ st.1.length + 2 * xs.length := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons nd tl ih =>
        intro st
        have hst1 : (splitNodeStep intervalEval st nd).1.length ≤ st.1.length + 2 := by
          dsimp [splitNodeStep]; split_ifs <;> simp
        exact (ih _).trans (by simp only [List.length_cons]; omega)
    exact (hfl_len act ([], lvs)).trans (by simp; omega)
  have hfold_ev := (splitRound_eval intervalProg (F := F)).1 act ([], lvs)
  change Computability.bitCostExpr F mc (splitRoundExpr intervalProg
    (act.map toSemNode, lvs.map toSemLeaf)) ≤ _
  dsimp only [splitRoundExpr]
  rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_nil, evalExpr_nil,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, bitCostExpr_letBind]
  have hfold_ev' : Computability.evalExpr F (.listFoldl (a := .prod .poly (.prod .nat .nat))
      (act.map toSemNode) ([], lvs.map toSemLeaf) (splitNodeStepExpr intervalProg)) =
      ((act.foldl (splitNodeStep intervalEval) ([], lvs)).1.map toSemNode,
       (act.foldl (splitNodeStep intervalEval) ([], lvs)).2.map toSemLeaf) := hfold_ev
  change 1 + (1 + (1 + (1 + (Computability.bitCostExpr F mc (.listFoldl (act.map toSemNode)
    ([], lvs.map toSemLeaf) (splitNodeStepExpr intervalProg)) +
    Computability.bitCostExpr F mc (.letBind (.fst (Computability.evalExpr F
      (.listFoldl (act.map toSemNode) ([], lvs.map toSemLeaf) (splitNodeStepExpr intervalProg))))
      fun nextRev ↦ .letBind (.snd (Computability.evalExpr F (.listFoldl (act.map toSemNode)
        ([], lvs.map toSemLeaf) (splitNodeStepExpr intervalProg)))) fun lvs' ↦
      .letBind (.listReverse nextRev) fun nextA ↦ .pair nextA lvs'))))) ≤ _
  rw [hfold_ev', bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_listReverse, evalExpr_listReverse, bitCostExpr_pair,
    show ((act.foldl (splitNodeStep intervalEval) ([], lvs)).1.map toSemNode).length =
      (act.foldl (splitNodeStep intervalEval) ([], lvs)).1.length from List.length_map _]
  have hsum48 : 1 + ((act.map toSemNode).map wSem).sum * (1 + 48 * StepU) ≤ 50 * (n * StepU) := by
    have hmul : ((act.map toSemNode).map wSem).sum * (1 + 48 * StepU) ≤ n * (49 * StepU) :=
      Nat.mul_le_mul hw_sum (by omega)
    have h1_nU : 4 ≤ n * StepU := hStepU_ge4.trans (Nat.le_mul_of_pos_left StepU hn)
    nlinarith
  have hfc' := hfold_w.2.trans hsum48
  set cFold := Computability.bitCostExpr F mc
    (.listFoldl (a := .prod .poly (.prod .nat .nat)) (act.map toSemNode)
      ([], lvs.map toSemLeaf) (splitNodeStepExpr intervalProg))
  set lenNext := (act.foldl (splitNodeStep intervalEval) ([], lvs)).1.length
  have h4n_nU : 4 * n ≤ n * StepU := by
    rw [mul_comm 4 n]; exact Nat.mul_le_mul_left n hStepU_ge4
  rw [show 54 * n * K1 ^ 2 * Z = 54 * (n * StepU) by dsimp [StepU]; ring]
  omega

/-- Correctness, leaf invariants, and dynamic bit-cost bound for `worklistSplitProg`. -/
theorem worklistSplitProg_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (g : ℕ → F[X])
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    {k B : ℕ} (hk : 1 ≤ k) (hB : 1 ≤ B) {f : F[X]} (hf_mon : f.Monic) (hf_sq : Squarefree f)
    (hn : 1 ≤ f.natDegree) (hf_dvd : f ∣ ∏ i ∈ Finset.Icc 1 k, g i)
    (hIntEval : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      Associated (intervalProg.eval F (h, (a, b))) ((∏ i ∈ Finset.Icc a b, g i) %ₘ h))
    (hIntCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      intervalProg.bitCost F mc (h, (a, b)) ≤ h.natDegree * B) :
    let leaves := (worklistSplitProg intervalProg).eval F (f, k)
    (∀ lf ∈ leaves, ValidLeaf g k lf) ∧ (leaves.map Prod.fst).prod = f ∧
      leaves.length ≤ f.natDegree ∧ (leaves.map (fun lf ↦ lf.1.natDegree)).sum = f.natDegree ∧
      (worklistSplitProg intervalProg).bitCost F mc (f, k) ≤
        90 * f.natDegree * (Computability.bitLen k + 1) ^ 3 *
          max B ((Computability.bitLen f.natDegree) ^ 2 *
            (Computability.bitLen (Fintype.card F)) ^ 2) := by
  set n := f.natDegree; set qBits := Computability.bitLen (Fintype.card F)
  set Z := max B ((Computability.bitLen n) ^ 2 * qBits ^ 2)
  have hZ_pos : 1 ≤ Z := hB.trans (le_max_left _ _)
  let intervalEval : F[X] → ℕ → ℕ → F[X] := fun h a b ↦ intervalProg.eval F (h, (a, b))
  let toSemNode : (F[X] × ℕ × ℕ) → Computability.ValTy.Sem F (.prod .poly (.prod .nat .nat)) :=
    fun nd ↦ (nd.1, (ULift.up nd.2.1, ULift.up nd.2.2))
  let toSemLeaf : (F[X] × ℕ) → Computability.ValTy.Sem F (.prod .poly .nat) :=
    fun lf ↦ (lf.1, ULift.up lf.2)
  let toSemSt : (List (F[X] × ℕ × ℕ) × List (F[X] × ℕ)) →
      Computability.ValTy.Sem F (.prod (.list (.prod .poly (.prod .nat .nat)))
        (.list (.prod .poly .nat))) :=
    fun st ↦ (st.1.map toSemNode, st.2.map toSemLeaf)
  obtain ⟨_, hround_ev⟩ := splitRound_eval intervalProg (F := F)
  have hiter_ev : ∀ (j : ℕ) (st : List (F[X] × ℕ × ℕ) × List (F[X] × ℕ)),
      Computability.natIterVal j (toSemSt st)
        (fun _ s ↦ Computability.evalExpr F (splitRoundExpr intervalProg s)) =
        toSemSt (Computability.natIterVal j st (fun _ s ↦ splitRoundFn intervalEval s)) := by
    intro j st; induction j with
    | zero => rfl
    | succ j ih => rw [natIterVal_succ, natIterVal_succ, ih, hround_ev]
  have hev_leaves : (worklistSplitProg intervalProg).eval F (f, k) =
      (Computability.natIterVal (Nat.clog 2 k + 1) ([(f, (1, k))], ([] : List (F[X] × ℕ)))
        (fun _ st ↦ splitRoundFn intervalEval st)).2.reverse := by
    rw [algProg_eval_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
      Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat,
      show (Equiv.ulift.symm k : ULift.{u} ℕ) = ULift.up k from rfl]
    dsimp only [worklistSplitProg]
    simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_natLit, evalExpr_pair,
      evalExpr_nil, evalExpr_cons, evalExpr_natClog2, evalExpr_natAdd, evalExpr_natIter]
    change (Computability.AlgType.toSem (R := F) (t := .list (.prod .poly .nat))).symm
      (Computability.evalExpr F (.letBind (.snd
        (Computability.natIterVal (Nat.clog 2 k + 1) (toSemSt ([(f, (1, k))], []))
          (fun _ s ↦ Computability.evalExpr F (splitRoundExpr intervalProg s))))
        fun lvsRev ↦ .listReverse lvsRev)) = _
    rw [hiter_ev (Nat.clog 2 k + 1) ([(f, (1, k))], []),
      evalExpr_letBind, evalExpr_snd, evalExpr_listReverse]
    dsimp [toSemSt, toSemLeaf]; rw [← List.map_reverse]; simp [Function.comp_def]
  obtain ⟨_, hlvs_rev, hprod_rev, hlen_le, hdeg_sum⟩ :=
    worklist_split_props hf_mon hf_sq hn hk hf_dvd intervalEval hIntEval
  rw [← hev_leaves] at hlvs_rev hprod_rev hlen_le hdeg_sum
  refine ⟨hlvs_rev, hprod_rev, hlen_le, hdeg_sum, ?_⟩
  set K1 := Computability.bitLen k + 1; set StepU := K1 ^ 2 * Z
  have hK1_pos : 1 ≤ K1 := by omega
  have hStepU_pos : 1 ≤ StepU := Nat.mul_pos (pow_pos hK1_pos 2) hZ_pos
  have hK1_StepU : K1 ≤ StepU :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) K1).trans (Nat.le_mul_of_pos_right _ hZ_pos)
  have hK1_sq_StepU : K1 ^ 2 ≤ StepU := Nat.le_mul_of_pos_right _ hZ_pos
  have hk_pow : k ≤ 2 ^ Nat.clog 2 k := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  have h0_wk : WorklistInv f g k (2 ^ (Nat.clog 2 k + 1)) ([(f, (1, k))], []) :=
    ⟨fun nd hnd ↦ by
      rw [List.mem_singleton.mp hnd]
      exact ⟨hf_mon, hf_sq, hn, le_rfl, hk, le_rfl, by dsimp; omega, hf_dvd⟩,
      fun _ h ↦ by simp at h, by simp⟩
  let Inv : ℕ → Computability.ValTy.Sem F
      (.prod (.list (.prod .poly (.prod .nat .nat))) (.list (.prod .poly .nat))) → Prop :=
    fun j s ↦ ∃ st : List (F[X] × ℕ × ℕ) × List (F[X] × ℕ),
      s = toSemSt st ∧ WorklistInv f g k (2 ^ (Nat.clog 2 k + 1 - j)) st
  have hiter_c := Computability.natIter_invariant_and_bitCost_le F mc
    (s := .prod (.list (.prod .poly (.prod .nat .nat))) (.list (.prod .poly .nat)))
    (Nat.clog 2 k + 1) (54 * n * StepU) (toSemSt ([(f, (1, k))], []))
    (fun _ s ↦ splitRoundExpr intervalProg s) Inv ⟨([(f, (1, k))], []), rfl, h0_wk⟩
    (fun j hj acc ⟨st, hst, hinv⟩ ↦ by
      subst hst
      rw [show Nat.clog 2 k + 1 - j = (Nat.clog 2 k - j) + 1 by omega] at hinv
      refine ⟨⟨splitRoundFn intervalEval st, hround_ev st, ?_⟩, ?_⟩
      · rw [show Nat.clog 2 k + 1 - (j + 1) = Nat.clog 2 k - j by omega]
        exact splitRoundFn_preserves intervalEval hIntEval hinv
      · exact (splitRoundExpr_bitCost mc g intervalProg hB hn hIntEval hIntCost st hinv
          (Nat.sub_le _ _)).trans_eq (by dsimp [StepU, K1, Z, n, qBits]; ring))
  have h1_nU : 1 ≤ n * StepU := Nat.mul_pos hn hStepU_pos
  have hclog_le : Nat.clog 2 k + 1 ≤ K1 := by have := clog_two_le_bitLen k; omega
  have hfi_k : Computability.fastIntOpCost k k ≤ 16 * (n * StepU) := by
    have hk_le : Computability.fastIntOpCost k k ≤ Computability.fastIntOpCost (k + k) 2 := by
      rw [Computability.fastIntOpCost_def, Computability.fastIntOpCost_def]
      have h1 : max (Computability.bitLen k) (Computability.bitLen k) ≤
          max (Computability.bitLen (k + k)) (Computability.bitLen 2) :=
        max_le ((Computability.bitLen_mono (by omega : k ≤ k + k)).trans (le_max_left _ _))
          ((Computability.bitLen_mono (by omega : k ≤ k + k)).trans (le_max_left _ _))
      exact Nat.mul_le_mul h1 (Nat.pow_le_pow_left (Computability.bitLen_mono h1) 2)
    exact hk_le.trans <| (fastIntOpCost_add_two_le k k k le_rfl le_rfl).trans
      (Nat.mul_le_mul_left 16 (hK1_sq_StepU.trans (Nat.le_mul_of_pos_left StepU hn)))
  have hfin_ev : Computability.evalExpr F (.natIter (ULift.up (Nat.clog 2 k + 1))
      (toSemSt ([(f, (1, k))], [])) (fun _ st ↦ splitRoundExpr intervalProg st)) =
      toSemSt (Computability.natIterVal (Nat.clog 2 k + 1) ([(f, (1, k))], [])
        (fun _ st ↦ splitRoundFn intervalEval st)) :=
    hiter_ev (Nat.clog 2 k + 1) ([(f, (1, k))], [])
  have hfin_len : (Computability.natIterVal (Nat.clog 2 k + 1) ([(f, (1, k))], [])
      (fun _ st ↦ splitRoundFn intervalEval st)).2.length ≤ n := by
    rw [hev_leaves, List.length_reverse] at hlen_le; exact hlen_le
  have hc_rounds' : Computability.bitCostExpr F mc (.natIter (ULift.up (Nat.clog 2 k + 1))
      (toSemSt ([(f, (1, k))], [])) (fun _ st ↦ splitRoundExpr intervalProg st)) ≤
      1 + K1 * (1 + 54 * n * StepU) :=
    hiter_c.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hclog_le) 1)
  have hclog_nU : Computability.bitLen (Nat.clog 2 k) ≤ n * StepU :=
    ((Computability.bitLen_mono (clog_two_le_bitLen k)).trans
      ((bitLen_le_self (Computability.bitLen_pos k)).trans (by omega))).trans
      (hK1_StepU.trans (Nat.le_mul_of_pos_left StepU hn))
  rw [algProg_bitCost_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat,
    show (Equiv.ulift.symm k : ULift.{u} ℕ) = ULift.up k from rfl]
  dsimp only [worklistSplitProg]
  rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind, bitCostExpr_nil, evalExpr_nil,
    bitCostExpr_letBind, bitCostExpr_cons, evalExpr_cons,
    bitCostExpr_letBind, bitCostExpr_nil, evalExpr_nil,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind, bitCostExpr_natClog2, evalExpr_natClog2,
    bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd, bitCostExpr_letBind]
  dsimp only
  rw [show ([(f, (ULift.up.{u} 1, ULift.up.{u} k))],
      ([] : List (F[X] × ULift.{u} ℕ))) = toSemSt ([(f, (1, k))], []) from rfl,
    hfin_ev, bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd, bitCostExpr_listReverse,
    show (toSemSt (Computability.natIterVal (Nat.clog 2 k + 1) ([(f, (1, k))], [])
      (fun _ st ↦ splitRoundFn intervalEval st))).2.length =
      (Computability.natIterVal (Nat.clog 2 k + 1) ([(f, (1, k))], [])
        (fun _ st ↦ splitRoundFn intervalEval st)).2.length from List.length_map _,
    Computability.bitLen_one]
  set cRounds := Computability.bitCostExpr F mc (.natIter (ULift.up (Nat.clog 2 k + 1))
    (toSemSt ([(f, (1, k))], [])) (fun _ st ↦ splitRoundExpr intervalProg st))
  set lenFin := (Computability.natIterVal (Nat.clog 2 k + 1) ([(f, (1, k))], [])
    (fun _ st ↦ splitRoundFn intervalEval st)).2.length
  set fiK := Computability.fastIntOpCost k k; set bClog := Computability.bitLen (Nat.clog 2 k)
  have h1_knU : 1 ≤ K1 * (n * StepU) := Nat.mul_pos hK1_pos h1_nU
  have hnU_knU : n * StepU ≤ K1 * (n * StepU) := Nat.le_mul_of_pos_left _ hK1_pos
  have h54 : 1 + K1 * (1 + 54 * n * StepU) ≤ 56 * (K1 * (n * StepU)) := by
    have : K1 * (1 + 54 * n * StepU) = K1 + 54 * (K1 * (n * StepU)) := by ring
    have : K1 ≤ K1 * (n * StepU) := Nat.le_mul_of_pos_right _ h1_nU
    omega
  have hfin_u : n ≤ K1 * (n * StepU) := by
    calc n = 1 * n * 1 := by ring
      _ ≤ K1 * n * StepU := Nat.mul_le_mul (Nat.mul_le_mul_right n hK1_pos) hStepU_pos
      _ = K1 * (n * StepU) := by ring
  rw [show 90 * n * K1 ^ 3 * Z = 90 * (K1 * (n * StepU)) by dsimp [StepU]; ring]
  omega

end Papers.arxiv_2511_10851
