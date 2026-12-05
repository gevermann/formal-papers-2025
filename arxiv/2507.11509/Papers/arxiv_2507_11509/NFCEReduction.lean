module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.NFCEProof
public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

/-!
# Theorem 1 (`theo:NFCE-PSPACEh`): PSPACE-Hardness of Optimal NFCE

Composes the game-theoretic equivalence `nfceHardInstance_mem_NFCEThreshold_iff` with a
polynomial-time shadowing-safe reduction `prenexCNFToDNF : PrenexCNF → PrenexDNF` from the
complement `TQBFCNFᶜ` of `TQBFCNF` (which is `PSPACE`-hard since `PSPACE` is closed under
complement) to `NFCEThreshold`, proving `NFCEThreshold_pspaceHard` (`theo:NFCE-PSPACEh`).
-/

public section

namespace Papers.arxiv_2507_11509

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity Cslib.Logic.PL

/-! ### `TQBFCNFᶜ` is PSPACE-Hard -/

/-- The complement of `TQBFCNF` is `PSPACE`-hard, because `PSPACE` is closed under complement. -/
theorem TQBFCNF_compl_pspaceHard : PSPACEHard encPrenexCNF TQBFCNFᶜ := by
  intro α encA A hA
  have hAc : Aᶜ ∈ PSPACE encA := compl_mem_PSPACE hA
  obtain ⟨f, hf, hred⟩ := TQBFCNF_pspaceHard encA Aᶜ hAc
  refine ⟨f, hf, fun x => ?_⟩
  simpa [Set.mem_compl_iff] using not_iff_not.mpr (hred x)

/-! ### Shadowing-Safe Reduction from `TQBFCNFᶜ` to `PrenexDNF` -/

/-- Decidable closedness check for a `PrenexCNF` instance: every literal variable in `x.matrix`
appears in `QBF.roundVars x.rounds`. -/
@[expose] def prenexCNFIsClosed (x : PrenexCNF) : Bool :=
  let rvs := QBF.roundVars x.rounds
  x.matrix.all fun cl => cl.all fun lit => rvs.any fun v => decide (v = lit.1)

/-- Map a variable `v` to `1 +` its rightmost index in `QBF.roundVars x.rounds`, using
`rev := (QBF.roundVars x.rounds).reverse`. -/
@[expose] def rebindVar (rev : List ℕ) (v : ℕ) : ℕ :=
  rev.length - rev.idxOf v

/-- Polynomial-time reduction mapping `x : PrenexCNF` to a well-formed `PrenexDNF` formula that is
true iff `x ∈ TQBFCNFᶜ`.

- If `x` is not closed, `x ∉ TQBFCNF` (`x ∈ TQBFCNFᶜ`), and we emit the trivially true formula
  `⟨1, [[]]⟩`.
- If `x` is closed with empty matrix, `x ∈ TQBFCNF` (`x ∉ TQBFCNFᶜ`), and we emit the trivially
  false formula `⟨1, [[(0, true), (0, false)]]⟩`.
- Otherwise, negating `∃ x₀ ∀ y₀ … ∃ x_{r-1} ∀ y_{r-1}, ⋀ cl` gives
  `∃ d₀ ∀ x₀ ∃ y₀ … ∀ x_{r-1} ∃ y_{r-1} ∀ d₁, ⋁_cl ⋀_{l ∈ cl} ¬l` with `r + 1` alternating
  rounds, where each variable is bound to its rightmost (innermost) occurrence in `x.rounds`. -/
@[expose] def prenexCNFToDNF (x : PrenexCNF) : PrenexDNF :=
  if prenexCNFIsClosed x then
    if x.matrix.isEmpty then
      ⟨1, [[(0, true), (0, false)]]⟩
    else
      let rev := (QBF.roundVars x.rounds).reverse
      ⟨x.rounds.length + 1,
        x.matrix.map fun cl => cl.map fun lit => (rebindVar rev lit.1, !lit.2)⟩
  else
    ⟨1, [[]]⟩

private theorem prenexCNFIsClosed_eq_true_iff (x : PrenexCNF) :
    prenexCNFIsClosed x = true ↔ (QBF.rounds x.rounds (QBF.ofCNF x.matrix)).Closed := by
  unfold prenexCNFIsClosed QBF.Closed
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq, QBF.mem_freeVars_rounds,
    QBF.mem_freeVars_ofCNF, not_and, not_not]
  have hvars : ∀ v, v ∈ x.matrix.vars ↔ ∃ cl ∈ x.matrix, ∃ lit ∈ cl, lit.1 = v := by
    intro v
    simp only [CNF.vars, List.mem_map, List.mem_flatten]
    constructor
    · rintro ⟨lit, ⟨cl, hcl, hlit⟩, rfl⟩
      exact ⟨cl, hcl, lit, hlit, rfl⟩
    · rintro ⟨cl, hcl, lit, hlit, rfl⟩
      exact ⟨lit, ⟨cl, hcl, hlit⟩, rfl⟩
  constructor
  · intro h v hv
    obtain ⟨cl, hcl, lit, hlit, rfl⟩ := (hvars v).mp hv
    obtain ⟨w, hw, hweq⟩ := h cl hcl lit hlit
    exact hweq ▸ hw
  · intro h cl hcl lit hlit
    exact ⟨lit.1, h lit.1 ((hvars lit.1).mpr ⟨cl, hcl, lit, hlit, rfl⟩), rfl⟩

/-- `prenexCNFToDNF x` is always well-formed. -/
theorem prenexCNFToDNF_wellFormed (x : PrenexCNF) : (prenexCNFToDNF x).WellFormed := by
  unfold prenexCNFToDNF; simp only [PrenexDNF.wellFormed_iff]
  split_ifs with hcl hemp
  · refine ⟨by decide, by simp, ?_⟩
    intro t ht l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> decide
  · have hmat_ne : x.matrix ≠ [] := by
      intro h; simp [h] at hemp
    refine ⟨Nat.succ_pos _, by simp [hmat_ne], ?_⟩
    intro t ht l hl
    obtain ⟨cl, hcl_mem, rfl⟩ := List.mem_map.mp ht
    obtain ⟨lit, hlit_mem, rfl⟩ := List.mem_map.mp hl
    dsimp only [rebindVar]
    have hlen : (QBF.roundVars x.rounds).reverse.length = 2 * x.rounds.length := by
      rw [List.length_reverse, QBF.length_roundVars]
    have hmem : lit.1 ∈ QBF.roundVars x.rounds := by
      unfold prenexCNFIsClosed at hcl
      simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hcl
      obtain ⟨w, hw, heq⟩ := hcl cl hcl_mem lit hlit_mem
      exact heq ▸ hw
    have hidx : (QBF.roundVars x.rounds).reverse.idxOf lit.1 <
        (QBF.roundVars x.rounds).reverse.length :=
      List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hmem)
    omega
  · refine ⟨by decide, by simp, ?_⟩
    intro t ht l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; cases hl

private theorem roundVars_getElem (ps : List (ℕ × ℕ)) {i : ℕ} (hi : i < ps.length) :
    (QBF.roundVars ps)[2 * i]'(by rw [QBF.length_roundVars]; omega) = ps[i].1 ∧
    (QBF.roundVars ps)[2 * i + 1]'(by rw [QBF.length_roundVars]; omega) = ps[i].2 := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simp [QBF.roundVars]
    | succ i =>
      have hi' : i < ps.length := by simpa using hi
      have h1 := ih hi'
      simp only [QBF.roundVars] at h1
      simp only [QBF.roundVars, List.flatMap_cons, List.cons_append, List.nil_append]
      constructor
      · have heq : 2 * (i + 1) = (2 * i) + 2 := by omega
        simpa [heq] using h1.1
      · have heq : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
        simpa [heq] using h1.2

private theorem rebindVar_bounds {rvs : List ℕ} {v : ℕ} (hv : v ∈ rvs) :
    1 ≤ rebindVar rvs.reverse v ∧ rebindVar rvs.reverse v ≤ rvs.length := by
  unfold rebindVar
  have hlt : rvs.reverse.idxOf v < rvs.reverse.length :=
    List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hv)
  rw [List.length_reverse] at hlt ⊢
  omega

private theorem rebindVar_getElem {rvs : List ℕ} {v : ℕ} (hv : v ∈ rvs) :
    rvs[rebindVar rvs.reverse v - 1]'(by
      have := rebindVar_bounds hv; omega) = v := by
  set j := rvs.reverse.idxOf v
  have hj : j < rvs.reverse.length := List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hv)
  have hget : rvs.reverse[j] = v := List.getElem_idxOf hj
  have hlen : rvs.reverse.length = rvs.length := List.length_reverse
  have hidx : rvs.length - 1 - j = rebindVar rvs.reverse v - 1 := by
    unfold rebindVar; rw [hlen]; omega
  calc rvs[rebindVar rvs.reverse v - 1]'(by have := rebindVar_bounds hv; omega)
      = rvs[rvs.length - 1 - j]'(by omega) := by congr 1; omega
    _ = rvs.reverse[j]'hj := (List.getElem_reverse (l := rvs) (i := j) hj).symm
    _ = v := hget

private theorem list_idxOf_getElem_le :
    ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length), l.idxOf l[k] ≤ k
  | [], _, hk => by simp at hk
  | a :: l, 0, _ => by simp [List.idxOf_cons_self]
  | a :: l, k + 1, hk => by
    have hk' : k < l.length := by simpa using hk
    by_cases h : a = l[k]'hk'
    · simp [h, List.idxOf_cons_self]
    · simp only [List.getElem_cons_succ, List.idxOf_cons_ne _ h]
      exact Nat.succ_le_succ (list_idxOf_getElem_le l k hk')

private theorem rebindVar_ge_of_getElem {rvs : List ℕ} {p : ℕ} (hp : p < rvs.length) :
    p + 1 ≤ rebindVar rvs.reverse rvs[p] := by
  unfold rebindVar
  have hlen : rvs.reverse.length = rvs.length := List.length_reverse
  have hrev : rvs.reverse[rvs.length - 1 - p]'(by rw [hlen]; omega) = rvs[p] := by
    rw [List.getElem_reverse]
    congr 1
    omega
  have hle : rvs.reverse.idxOf rvs[p] ≤ rvs.length - 1 - p := by
    rw [← hrev]
    exact list_idxOf_getElem_le rvs.reverse (rvs.length - 1 - p) (by rw [hlen]; omega)
  omega

private theorem eval_rounds_top (ps : List (ℕ × ℕ)) (σ : ℕ → Bool) :
    (QBF.rounds ps QBF.top).eval σ = true := by
  induction ps generalizing σ with
  | nil => rfl
  | cons p ps ih =>
    have hfold : List.foldr (fun q acc => QBF.ex q.1 (QBF.all q.2 acc)) QBF.top ps =
        QBF.rounds ps QBF.top := rfl
    dsimp only [QBF.rounds, List.foldr_cons]
    simp only [QBF.eval_ex, QBF.eval_all, hfold, ih]
    rfl

private theorem dnfSat_neg_iff {Φterms : List (List (ℕ × Bool))} {mat : CNF ℕ}
    {rev : List ℕ} {σ θ : ℕ → Bool}
    (hΦ : Φterms = mat.map fun cl => cl.map fun lit => (rebindVar rev lit.1, !lit.2))
    (hagree : ∀ cl ∈ mat, ∀ lit ∈ cl, θ (rebindVar rev lit.1) = σ lit.1) :
    dnfSat θ Φterms ↔ CNF.eval σ mat = false := by
  rw [hΦ]
  simp only [dnfSat_iff, dnfTermSat_iff]
  rw [← Bool.not_eq_true, CNF.eval_eq_true_iff]
  push Not
  constructor
  · rintro ⟨t, ht, hsat⟩
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp ht
    refine ⟨cl, hcl, ?_⟩
    simp only [ne_eq, Clause.eval_eq_true_iff]
    push Not
    intro lit hlit
    have h1 := hsat (rebindVar rev lit.1, !lit.2) (List.mem_map_of_mem hlit)
    dsimp only at h1
    rw [hagree cl hcl lit hlit] at h1
    simp [h1]
  · rintro ⟨cl, hcl, hfalse⟩
    refine ⟨cl.map fun lit => (rebindVar rev lit.1, !lit.2), List.mem_map_of_mem hcl, ?_⟩
    intro l hl
    obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp hl
    dsimp only
    simp only [ne_eq, Clause.eval_eq_true_iff] at hfalse
    push Not at hfalse
    have hne := hfalse lit hlit
    rw [hagree cl hcl lit hlit]
    cases hσ : σ lit.1 <;> cases hpol : lit.2 <;> simp_all

/-- Correctness of `prenexCNFToDNF`: `prenexCNFToDNF x` is true iff `x ∈ TQBFCNFᶜ`. -/
theorem prenexCNFToDNF_isTrue_iff (x : PrenexCNF) :
    (prenexCNFToDNF x).IsTrue ↔ x ∈ TQBFCNFᶜ := by
  unfold prenexCNFToDNF
  rw [Set.mem_compl_iff, mem_TQBFCNF, mem_TQBF]
  split_ifs with hcl hemp
  · have hclosed := (prenexCNFIsClosed_eq_true_iff x).mp hcl
    have hnil : x.matrix = [] := by simpa using hemp
    have hin : (QBF.rounds x.rounds (QBF.ofCNF x.matrix)).Closed ∧
        (QBF.rounds x.rounds (QBF.ofCNF x.matrix)).eval (fun _ => false) = true := by
      refine ⟨hclosed, ?_⟩
      rw [hnil]; exact eval_rounds_top x.rounds _
    simp only [hin, and_self, not_true_eq_false, iff_false]
    intro htrue
    rw [PrenexDNF.isTrue_iff, PrenexDNF.evalFrom_iff] at htrue
    simp only [Nat.zero_lt_one, ↓reduceIte] at htrue
    obtain ⟨bx, hbx⟩ := htrue
    have h1 := hbx false
    rw [PrenexDNF.evalFrom_iff] at h1
    simp only [lt_self_iff_false, ↓reduceIte, dnfSat_iff, dnfTermSat_iff, List.mem_cons,
      List.not_mem_nil, or_false] at h1
    obtain ⟨t, rfl, hsat⟩ := h1
    have hT := hsat (0, true) (by simp)
    have hF := hsat (0, false) (by simp)
    simp only at hT hF
    rw [hT] at hF
    cases hF
  · have hclosed := (prenexCNFIsClosed_eq_true_iff x).mp hcl
    simp only [hclosed, true_and, Bool.not_eq_true]
    set rvs := QBF.roundVars x.rounds
    let rev := rvs.reverse
    set Φ : PrenexDNF := ⟨x.rounds.length + 1,
      x.matrix.map fun cl => cl.map fun lit => (rebindVar rev lit.1, !lit.2)⟩
    have hmem_mat : ∀ cl ∈ x.matrix, ∀ lit ∈ cl, lit.1 ∈ rvs := by
      unfold prenexCNFIsClosed at hcl
      simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hcl
      intro cl hcl_m lit hlit_m
      obtain ⟨w, hw, heq⟩ := hcl cl hcl_m lit hlit_m
      exact heq ▸ hw
    have hlen_rvs : rvs.length = 2 * x.rounds.length := QBF.length_roundVars x.rounds
    -- Core induction: at round boundary `i ≤ x.rounds.length`, matching assignments below `2 * i`
    have hstep : ∀ d i (σ θ : ℕ → Bool), x.rounds.length - i = d → i ≤ x.rounds.length →
        (∀ v ∈ rvs, rebindVar rev v ≤ 2 * i → θ (rebindVar rev v) = σ v) →
        ((∀ bu : Bool, Φ.evalFrom (i + 1) (Function.update θ (2 * i + 1) bu)) ↔
          (QBF.rounds (x.rounds.drop i) (QBF.ofCNF x.matrix)).eval σ = false) := by
      intro d
      induction d with
      | zero =>
        intro i σ θ hd hi hagree
        have hir : i = x.rounds.length := by omega
        subst hir
        rw [List.drop_length]
        simp only [QBF.rounds, List.foldr_nil, QBF.eval_ofCNF]
        have hbase : ∀ bu : Bool,
            Φ.evalFrom (x.rounds.length + 1) (Function.update θ (2 * x.rounds.length + 1) bu) ↔
            dnfSat θ Φ.terms := by
          intro bu
          rw [PrenexDNF.evalFrom_iff]
          have hge : ¬ x.rounds.length + 1 < Φ.numRounds := by simp [Φ]
          simp only [hge, ↓reduceIte]
          refine exists_congr fun t => and_congr_right fun ht => forall₂_congr fun l hl => ?_
          obtain ⟨cl, hcl_m, rfl⟩ := List.mem_map.mp ht
          obtain ⟨lit, hlit_m, rfl⟩ := List.mem_map.mp hl
          have hle : rebindVar rev lit.1 ≤ 2 * x.rounds.length := by
            rw [← hlen_rvs]
            exact (rebindVar_bounds (hmem_mat cl hcl_m lit hlit_m)).2
          rw [Function.update_of_ne (show rebindVar rev lit.1 ≠ 2 * x.rounds.length + 1 by omega)]
        simp only [hbase, forall_const]
        exact dnfSat_neg_iff rfl fun cl hcl_m lit hlit_m =>
          hagree lit.1 (hmem_mat cl hcl_m lit hlit_m)
            (hlen_rvs ▸ (rebindVar_bounds (hmem_mat cl hcl_m lit hlit_m)).2)
      | succ d ih =>
        intro i σ θ hd hi hagree
        have hilt : i < x.rounds.length := by omega
        have hdrop : x.rounds.drop i = x.rounds[i] :: x.rounds.drop (i + 1) :=
          List.drop_eq_getElem_cons hilt
        rw [hdrop]
        simp only [QBF.rounds, List.foldr_cons, QBF.eval_ex, QBF.eval_all,
          Bool.or_eq_false_iff, Bool.and_eq_false_iff]
        have hPhi_step : ∀ bu : Bool,
            Φ.evalFrom (i + 1) (Function.update θ (2 * i + 1) bu) ↔
            ∃ be : Bool, ∀ bu' : Bool,
              Φ.evalFrom (i + 2)
                (Function.update
                  (Function.update (Function.update θ (2 * i + 1) bu) (2 * i + 2) be)
                  (2 * i + 3) bu') := by
          intro bu
          conv_lhs => rw [PrenexDNF.evalFrom_iff]
          have hlt' : i + 1 < Φ.numRounds := by simp [Φ]; omega
          simp only [hlt', ↓reduceIte]
          rfl
        have hagree_next : ∀ (bu be : Bool), ∀ v ∈ rvs, rebindVar rev v ≤ 2 * (i + 1) →
            Function.update (Function.update θ (2 * i + 1) bu) (2 * i + 2) be
              (rebindVar rev v) =
            Function.update (Function.update σ x.rounds[i].1 bu) x.rounds[i].2 be v := by
          intro bu be v hv hle
          have hge1 : 1 ≤ rebindVar rev v := (rebindVar_bounds hv).1
          have hrv := roundVars_getElem x.rounds hilt
          by_cases h2 : rebindVar rev v = 2 * i + 2
          · have hvy : v = x.rounds[i].2 := by
              have hg := rebindVar_getElem hv
              calc v = rvs[rebindVar rvs.reverse v - 1]'(by have := rebindVar_bounds hv; omega) :=
                    hg.symm
                _ = rvs[2 * i + 1]'(by omega) := by congr 1; change rebindVar rev v - 1 = _; omega
                _ = x.rounds[i].2 := hrv.2
            rw [h2, hvy]
            simp
          · by_cases h1 : rebindVar rev v = 2 * i + 1
            · have hvx : v = x.rounds[i].1 := by
                have hg := rebindVar_getElem hv
                calc v = rvs[rebindVar rvs.reverse v - 1]'(by have := rebindVar_bounds hv; omega) :=
                      hg.symm
                  _ = rvs[2 * i]'(by omega) := by congr 1; change rebindVar rev v - 1 = _; omega
                  _ = x.rounds[i].1 := hrv.1
              have hne_y : v ≠ x.rounds[i].2 := by
                intro heq
                have hge : (2 * i + 1) + 1 ≤ rebindVar rev (rvs[2 * i + 1]'(by omega)) :=
                  rebindVar_ge_of_getElem (rvs := rvs) (p := 2 * i + 1) (by omega)
                have hrv2 : rvs[2 * i + 1]'(by omega) = x.rounds[i].2 := hrv.2
                rw [hrv2, ← heq] at hge
                omega
              rw [h1, Function.update_of_ne (by omega), Function.update_self,
                Function.update_of_ne hne_y, hvx, Function.update_self]
            · have hle' : rebindVar rev v ≤ 2 * i := by omega
              have hne_x : v ≠ x.rounds[i].1 := by
                intro heq
                have hge : (2 * i) + 1 ≤ rebindVar rev (rvs[2 * i]'(by omega)) :=
                  rebindVar_ge_of_getElem (rvs := rvs) (p := 2 * i) (by omega)
                have hrv1 : rvs[2 * i]'(by omega) = x.rounds[i].1 := hrv.1
                rw [hrv1, ← heq] at hge
                omega
              have hne_y : v ≠ x.rounds[i].2 := by
                intro heq
                have hge : (2 * i + 1) + 1 ≤ rebindVar rev (rvs[2 * i + 1]'(by omega)) :=
                  rebindVar_ge_of_getElem (rvs := rvs) (p := 2 * i + 1) (by omega)
                have hrv2 : rvs[2 * i + 1]'(by omega) = x.rounds[i].2 := hrv.2
                rw [hrv2, ← heq] at hge
                omega
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne hne_y, Function.update_of_ne hne_x]
              exact hagree v hv hle'
        simp only [hPhi_step]
        have hih : ∀ bu be : Bool,
            (∀ bu' : Bool, Φ.evalFrom (i + 2)
              (Function.update
                (Function.update (Function.update θ (2 * i + 1) bu) (2 * i + 2) be)
                (2 * i + 3) bu')) ↔
            (QBF.rounds (x.rounds.drop (i + 1)) (QBF.ofCNF x.matrix)).eval
              (Function.update (Function.update σ x.rounds[i].1 bu) x.rounds[i].2 be) = false :=
          fun bu be => ih (i + 1) _ _ (by omega) (by omega) (hagree_next bu be)
        simp only [hih]
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · obtain ⟨be, hbe⟩ := h false; cases be <;> [exact Or.inl hbe; exact Or.inr hbe]
          · obtain ⟨be, hbe⟩ := h true; cases be <;> [exact Or.inl hbe; exact Or.inr hbe]
        · rintro ⟨hF, hT⟩ bu
          cases bu
          · rcases hF with h | h <;> exact ⟨_, h⟩
          · rcases hT with h | h <;> exact ⟨_, h⟩
    -- Apply `hstep` at `i = 0`: `Agree 0` holds vacuously for every `b₀ : Bool`!
    rw [PrenexDNF.isTrue_iff, PrenexDNF.evalFrom_iff]
    have h0lt : 0 < Φ.numRounds := by simp [Φ]
    simp only [h0lt, ↓reduceIte]
    have h0iff : ∀ b₀ : Bool,
        (∀ bu : Bool, Φ.evalFrom 1
          (Function.update (Function.update (fun _ => false) 0 b₀) 1 bu)) ↔
        (QBF.rounds x.rounds (QBF.ofCNF x.matrix)).eval (fun _ => false) = false := by
      intro b₀
      simpa using hstep x.rounds.length 0 (fun _ => false)
        (Function.update (fun _ => false) 0 b₀) (by omega) (Nat.zero_le _) (fun v hv hle => by
          have : 1 ≤ rebindVar rev v := (rebindVar_bounds hv).1
          omega)
    simp only [h0iff, exists_const]
  · have hnot : ¬ (QBF.rounds x.rounds (QBF.ofCNF x.matrix)).Closed := by
      rw [← prenexCNFIsClosed_eq_true_iff]
      simp [hcl]
    simp only [hnot, false_and, not_false_eq_true, iff_true]
    rw [PrenexDNF.isTrue_iff, PrenexDNF.evalFrom_iff]
    simp only [Nat.zero_lt_one, ↓reduceIte]
    refine ⟨false, fun _ => ?_⟩
    rw [PrenexDNF.evalFrom_iff]
    simp [dnfSat_iff, dnfTermSat_iff]

/-! ### Polynomial-Time Computability of `prenexCNFToDNF` and `nfceHardInstance` -/

/-- `prenexCNFToDNF` is computable in polynomial time. -/
theorem computableInPolyTime_prenexCNFToDNF :
    ComputableInPolyTime prenexCNFToDNF encPrenexCNF encPrenexDNF := by
  have hrounds : ComputableInPolyTime (fun x : PrenexCNF => x.rounds)
      encPrenexCNF (encList (encPair encNat encNat)) :=
    encPrenexCNF_rounds_polyTime id'
  have hmat : ComputableInPolyTime (fun x : PrenexCNF => x.matrix)
      encPrenexCNF (encList (encList (encPair encNat encBool))) :=
    encPrenexCNF_matrix_polyTime id'
  have hrvs : ComputableInPolyTime (fun x : PrenexCNF => QBF.roundVars x.rounds)
      encPrenexCNF (encList encNat) := by
    have hpair2 : ComputableInPolyTime (fun p : ℕ × ℕ => [p.1, p.2])
        (encPair encNat encNat) (encList encNat) := by fun_prop
    exact flatMapWithInput hrounds (hpair2.comp (snd encPrenexCNF (encPair encNat encNat)))
  have hclosed : ComputableInPolyTime prenexCNFIsClosed encPrenexCNF encBool := by
    unfold prenexCNFIsClosed
    have hlit : ComputableInPolyTime
        (fun p : (PrenexCNF × List (ℕ × Bool)) × (ℕ × Bool) =>
          (QBF.roundVars p.1.1.rounds).any fun v => decide (v = p.2.1))
        (encPair (encPair encPrenexCNF (encList (encPair encNat encBool))) (encPair encNat encBool))
        encBool := by
      refine anyWithInput
        (hrvs.comp ((fst encPrenexCNF _).comp (fst _ _))) ?_
      have hv := snd (encPair (encPair encPrenexCNF (encList (encPair encNat encBool)))
        (encPair encNat encBool)) encNat
      have hl1 := (fst encNat encBool).comp
        ((snd (encPair encPrenexCNF (encList (encPair encNat encBool)))
          (encPair encNat encBool)).comp (fst _ encNat))
      exact decide_eq' hv hl1
    have hcl : ComputableInPolyTime
        (fun p : PrenexCNF × List (ℕ × Bool) =>
          p.2.all fun lit => (QBF.roundVars p.1.rounds).any fun v => decide (v = lit.1))
        (encPair encPrenexCNF (encList (encPair encNat encBool))) encBool :=
      allWithInput (snd encPrenexCNF _) hlit
    exact allWithInput hmat hcl
  have hemp : ComputableInPolyTime (fun x : PrenexCNF => x.matrix.isEmpty)
      encPrenexCNF encBool :=
    (listIsEmpty' (encList (encPair encNat encBool))).comp hmat
  have hrev : ComputableInPolyTime (fun x : PrenexCNF => (QBF.roundVars x.rounds).reverse)
      encPrenexCNF (encList encNat) :=
    (listReverse encNat).comp hrvs
  have hterms : ComputableInPolyTime
      (fun x : PrenexCNF =>
        x.matrix.map fun cl =>
          cl.map fun lit => (rebindVar (QBF.roundVars x.rounds).reverse lit.1, !lit.2))
      encPrenexCNF (encList (encList (encPair encUnary encBool))) := by
    have hlit : ComputableInPolyTime
        (fun p : (PrenexCNF × List (ℕ × Bool)) × (ℕ × Bool) =>
          (rebindVar (QBF.roundVars p.1.1.rounds).reverse p.2.1, !p.2.2))
        (encPair (encPair encPrenexCNF (encList (encPair encNat encBool))) (encPair encNat encBool))
        (encPair encUnary encBool) := by
      let encCl := encList (encPair encNat encBool)
      let encQ := encPair encPrenexCNF encCl
      have hrev' := hrev.comp ((fst encPrenexCNF encCl).comp (fst encQ (encPair encNat encBool)))
      have hl1 := (fst encNat encBool).comp (snd encQ (encPair encNat encBool))
      have hl2 := (snd encNat encBool).comp (snd encQ (encPair encNat encBool))
      have hlen := (length encNat).comp hrev'
      have hidx := idxOfWithInput hrev' hl1
      have hvar : ComputableInPolyTime
          (fun p : (PrenexCNF × List (ℕ × Bool)) × (ℕ × Bool) =>
            rebindVar (QBF.roundVars p.1.1.rounds).reverse p.2.1)
          (encPair (encPair encPrenexCNF (encList (encPair encNat encBool)))
            (encPair encNat encBool)) encUnary :=
        unary_sub' hlen hidx
      exact hvar.prod (bool_not.comp hl2)
    have hcl := mapWithInput
      (f := fun (q : PrenexCNF × List (ℕ × Bool)) (lit : ℕ × Bool) =>
        (rebindVar (QBF.roundVars q.1.rounds).reverse lit.1, !lit.2))
      (snd encPrenexCNF (encList (encPair encNat encBool))) hlit
    exact mapWithInput
      (f := fun (x : PrenexCNF) (cl : List (ℕ × Bool)) =>
        cl.map fun lit => (rebindVar (QBF.roundVars x.rounds).reverse lit.1, !lit.2))
      hmat hcl
  have hnr : ComputableInPolyTime (fun x : PrenexCNF => x.rounds.length + 1)
      encPrenexCNF encUnary :=
    unary_add' ((length (encPair encNat encNat)).comp hrounds) (const 1)
  have hmain : ComputableInPolyTime
      (fun x : PrenexCNF =>
        (⟨x.rounds.length + 1,
          x.matrix.map fun cl =>
            cl.map fun lit => (rebindVar (QBF.roundVars x.rounds).reverse lit.1, !lit.2)⟩ :
          PrenexDNF))
      encPrenexCNF encPrenexDNF :=
    encPrenexDNF_mk_polyTime hnr hterms
  exact ComputableInPolyTime.ite hclosed
    (ComputableInPolyTime.ite hemp (const (⟨1, [[(0, true), (0, false)]]⟩ : PrenexDNF)) hmain)
    (const (⟨1, [[]]⟩ : PrenexDNF))

private theorem computableInPolyTime_rat_inv_unary {α : Type} {encIn : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => (1 : ℚ) / ((f x : ℕ) : ℚ)) encIn encRat := by
  have hbin := unary_to_binary.comp hf
  have hres := rat_divInt' (const (1 : ℤ)) (intBin_natCast.comp hbin)
  refine hres.of_enc_eq fun x => congrArg encRat ?_
  dsimp only [Function.comp_def]
  rw [Rat.divInt_eq_div, Int.cast_one, Int.cast_natCast]

private theorem computableInPolyTime_nfcePaySingle {α : Type} {encIn : α ↪ List Bool}
    {fn fp : α → ℕ} {fv : α → ℚ}
    (hn : ComputableInPolyTime fn encIn encUnary)
    (hp : ComputableInPolyTime fp encIn encUnary)
    (hv : ComputableInPolyTime fv encIn encRat) :
    ComputableInPolyTime (fun x => nfcePaySingle (fn x) (fp x) (fv x))
      encIn (encList encRat) := by
  have hbody : ComputableInPolyTime
      (fun r : α × ℕ => if r.2 = fp r.1 then fv r.1 else 0)
      (encPair encIn encUnary) encRat := by
    have hite := ComputableInPolyTime.ite
      (decide_eq' (snd encIn encUnary) (hp.comp (fst encIn encUnary)))
      (hv.comp (fst encIn encUnary)) (const (0 : ℚ))
    exact hite.of_enc_eq fun r => congrArg encRat (by simp [decide_eq_true_eq])
  exact (mapWithInput (f := fun x q => if q = fp x then fv x else 0)
    (unary_range' (unary_add' hn (const 2))) hbody).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_nfcePayCheck {α : Type} {encIn : α ↪ List Bool}
    {fn fj : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary)
    (hj : ComputableInPolyTime fj encIn encUnary) :
    ComputableInPolyTime (fun x => nfcePayCheck (fn x) (fj x)) encIn (encList encRat) := by
  have hbody : ComputableInPolyTime
      (fun r : α × ℕ => if r.2 = 1 then (2 : ℚ) else if r.2 = fj r.1 + 2 then 1 else 0)
      (encPair encIn encUnary) encRat := by
    have hq := snd encIn encUnary
    have hj' := hj.comp (fst encIn encUnary)
    have hite : ComputableInPolyTime
        (fun r : α × ℕ =>
          if decide (r.2 = 1) = true then (2 : ℚ)
          else if decide (r.2 = fj r.1 + 2) = true then 1 else 0)
        (encPair encIn encUnary) encRat :=
      ComputableInPolyTime.ite (decide_eq' hq (const 1)) (const (2 : ℚ))
        (ComputableInPolyTime.ite (decide_eq' hq (unary_add' hj' (const 2)))
          (const (1 : ℚ)) (const (0 : ℚ)))
    exact hite.of_enc_eq fun r => congrArg encRat (by simp [decide_eq_true_eq])
  exact (mapWithInput
    (f := fun x q => if q = 1 then (2 : ℚ) else if q = fj x + 2 then 1 else 0)
    (unary_range' (unary_add' hn (const 2))) hbody).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_nfcePayZero {α : Type} {encIn : α ↪ List Bool}
    {fn : α → ℕ} (hn : ComputableInPolyTime fn encIn encUnary) :
    ComputableInPolyTime (fun x => nfcePayZero (fn x)) encIn (encList encRat) :=
  (replicate (unary_add' hn (const 2)) (const (0 : ℚ))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_nfceRootNode :
    ComputableInPolyTime (fun Φ : PrenexDNF => nfceRootNode Φ.numRounds)
      encPrenexDNF encNodeSpec := by
  have hn : ComputableInPolyTime (fun Φ : PrenexDNF => Φ.numRounds) encPrenexDNF encUnary :=
    encPrenexDNF_numRounds_polyTime id'
  have hp := computableInPolyTime_rat_inv_unary (unary_mul' (const 2) hn)
  have hbody : ComputableInPolyTime
      (fun p : PrenexDNF × ℕ => (1 / ((2 * p.1.numRounds : ℕ) : ℚ), 1 + p.2))
      (encPair encPrenexDNF encUnary) (encPair encRat encNat) :=
    ((hp.comp (fst encPrenexDNF encUnary)).prod
      (unary_to_binary.comp (unary_add' (const 1) (snd encPrenexDNF encUnary)))).of_enc_eq
      fun _ => rfl
  have hedges := mapWithInput
    (f := fun Φ z => (1 / ((2 * Φ.numRounds : ℕ) : ℚ), 1 + z))
    (unary_range' (unary_mul' (const 2) hn)) hbody
  exact (encNodeSpec_chance_polyTime hedges).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_nfceLayer1 :
    ComputableInPolyTime (fun Φ : PrenexDNF => nfceLayer1 Φ.numRounds)
      encPrenexDNF (encList encNodeSpec) := by
  have hn : ComputableInPolyTime (fun Φ : PrenexDNF => Φ.numRounds) encPrenexDNF encUnary :=
    encPrenexDNF_numRounds_polyTime id'
  simp only [nfceLayer1_eq, nfceCNode_eq]
  refine mapWithInput (unary_range' (unary_mul' (const 2) hn)) ?_
  have hn' := hn.comp (fst encPrenexDNF encUnary)
  have hz := snd encPrenexDNF encUnary
  have hcF := unary_to_binary.comp
    (unary_add' (unary_add' (unary_add' (unary_mul' (const 2) hn') (const 1))
      (unary_mul' (const 2) hz)) (const (Bool.toNat false)))
  have hcT := unary_to_binary.comp
    (unary_add' (unary_add' (unary_add' (unary_mul' (const 2) hn') (const 1))
      (unary_mul' (const 2) hz)) (const (Bool.toNat true)))
  have hch : ComputableInPolyTime
      (fun p : PrenexDNF × ℕ =>
        [2 * p.1.numRounds + 1 + 2 * p.2 + false.toNat,
          2 * p.1.numRounds + 1 + 2 * p.2 + true.toNat])
      (encPair encPrenexDNF encUnary) (encList encNat) :=
    ((cons encNat).comp (hcF.prod ((cons encNat).comp (hcT.prod (const []))))).of_enc_eq
      fun _ => rfl
  exact (encNodeSpec_decision_polyTime (const 0) (unary_to_binary.comp hz) hch).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_nfceLayer2 :
    ComputableInPolyTime (fun Φ : PrenexDNF => nfceLayer2 Φ.numRounds)
      encPrenexDNF (encList encNodeSpec) := by
  have hn : ComputableInPolyTime (fun Φ : PrenexDNF => Φ.numRounds) encPrenexDNF encUnary :=
    encPrenexDNF_numRounds_polyTime id'
  have hn' := hn.comp (fst encPrenexDNF encUnary)
  have hidx := snd encPrenexDNF encUnary
  have hz := unary_div' hidx (const 2)
  have hb := decide_eq' (unary_mod' hidx (const 2)) (const 1)
  have hi := unary_div' hz (const 2)
  have hdeg := unary_add' (unary_sub' hn' hi) (const 1)
  have hp := computableInPolyTime_rat_inv_unary hdeg
  have hF := unary_to_binary.comp
    (unary_add' (unary_add' (unary_add' (unary_mul' (const 6) hn') (const 1))
      (unary_mul' (const 2) hz)) (bool_toUnary.comp hb))
  have hUbody : ComputableInPolyTime
      (fun q : (PrenexDNF × ℕ) × ℕ =>
        let z := q.1.2 / 2
        let b := decide (q.1.2 % 2 = 1)
        let i := z / 2
        (1 / ((q.1.1.numRounds - i + 1 : ℕ) : ℚ),
          10 * q.1.1.numRounds + 1 + 2 * (i + q.2) * (i + q.2 + 1) + 2 * z + b.toNat))
      (encPair (encPair encPrenexDNF encUnary) encUnary) (encPair encRat encNat) := by
    have hfst := fst (encPair encPrenexDNF encUnary) encUnary
    have hd := snd (encPair encPrenexDNF encUnary) encUnary
    have hp' := hp.comp hfst
    have hn'' := hn'.comp hfst
    have hz' := hz.comp hfst
    have hb' := hb.comp hfst
    have hi' := hi.comp hfst
    have hid := unary_add' hi' hd
    have hU := unary_to_binary.comp
      (unary_add' (unary_add' (unary_add'
        (unary_add' (unary_mul' (const 10) hn'') (const 1))
        (unary_mul' (unary_mul' (const 2) hid) (unary_add' hid (const 1))))
        (unary_mul' (const 2) hz')) (bool_toUnary.comp hb'))
    exact (hp'.prod hU).of_enc_eq fun _ => rfl
  have hUlist := mapWithInput
    (f := fun (p : PrenexDNF × ℕ) (d : ℕ) =>
      let z := p.2 / 2
      let b := decide (p.2 % 2 = 1)
      let i := z / 2
      (1 / ((p.1.numRounds - i + 1 : ℕ) : ℚ),
        10 * p.1.numRounds + 1 + 2 * (i + d) * (i + d + 1) + 2 * z + b.toNat))
    (unary_range' (unary_sub' hn' hi)) hUbody
  have hnode := encNodeSpec_chance_polyTime
    ((cons (encPair encRat encNat)).comp ((hp.prod hF).prod hUlist))
  exact (mapWithInput
    (f := fun Φ idx =>
      let z := idx / 2
      let b := decide (idx % 2 = 1)
      let i := z / 2
      let p : ℚ := 1 / ((Φ.numRounds - i + 1 : ℕ) : ℚ)
      NodeSpec.chance
        ((p, nfceFNode Φ.numRounds z b) ::
          (List.range (Φ.numRounds - i)).map fun d => (p, nfceUNode Φ.numRounds (i + d) z b)))
    (unary_range' (unary_mul' (const 4) hn))
    (hnode.of_enc_eq fun _ => rfl)).of_enc_eq fun _ => rfl

private theorem nfce_numRounds_polyTime :
    ComputableInPolyTime (fun Φ : PrenexDNF => Φ.numRounds) encPrenexDNF encUnary :=
  encPrenexDNF_numRounds_polyTime id'

private theorem nfce_terms_polyTime :
    ComputableInPolyTime (fun Φ : PrenexDNF => Φ.terms)
      encPrenexDNF (encList (encList (encPair encUnary encBool))) :=
  encPrenexDNF_terms_polyTime id'

private theorem nfce_termsLen_polyTime :
    ComputableInPolyTime (fun Φ : PrenexDNF => Φ.terms.length) encPrenexDNF encUnary :=
  (length (encList (encPair encUnary encBool))).comp nfce_terms_polyTime

private theorem computableInPolyTime_nfceLayer3a :
    ComputableInPolyTime (fun Φ : PrenexDNF => nfceLayer3a Φ.numRounds Φ.terms.length)
      encPrenexDNF (encList encNodeSpec) := by
  have hn' := nfce_numRounds_polyTime.comp (fst encPrenexDNF encUnary)
  have hm' := nfce_termsLen_polyTime.comp (fst encPrenexDNF encUnary)
  have hidx := snd encPrenexDNF encUnary
  have hz := unary_div' hidx (const 2)
  have hb := decide_eq' (unary_mod' hidx (const 2)) (const 1)
  have hbase := unary_add' (unary_add' (unary_mul' (const 10) hn') (const 1))
    (unary_mul' (unary_mul' (const 2) hn') (unary_add' hn' (const 1)))
  have hchBody := unary_to_binary.comp (unary_add'
    (unary_add' (hbase.comp (fst (encPair encPrenexDNF encUnary) encUnary))
      (unary_mul'
        (unary_add' (unary_mul' (const 2) (hz.comp (fst (encPair encPrenexDNF encUnary) encUnary)))
          (bool_toUnary.comp (hb.comp (fst (encPair encPrenexDNF encUnary) encUnary))))
        (hm'.comp (fst (encPair encPrenexDNF encUnary) encUnary))))
    (snd (encPair encPrenexDNF encUnary) encUnary))
  have hch := mapWithInput
    (f := fun (p : PrenexDNF × ℕ) (k : ℕ) =>
      nfceFLeaf p.1.numRounds p.1.terms.length (p.2 / 2) (decide (p.2 % 2 = 1)) k)
    (unary_range' hm') (hchBody.of_enc_eq fun _ => rfl)
  have hnode := encNodeSpec_decision_polyTime (const 1) (const 0) hch
  exact (mapWithInput
    (f := fun Φ idx =>
      NodeSpec.decision 1 0
        ((List.range Φ.terms.length).map fun k =>
          nfceFLeaf Φ.numRounds Φ.terms.length (idx / 2) (decide (idx % 2 = 1)) k))
    (unary_range' (unary_mul' (const 4) nfce_numRounds_polyTime))
    (hnode.of_enc_eq fun _ => rfl)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_nfceLayer3b_hubase :
    ComputableInPolyTime
      (fun r : (PrenexDNF × ℕ) × ℕ =>
        nfceULeafBase r.1.1.numRounds r.1.1.terms.length + (4 * r.1.2 * r.1.2 + 6 * r.1.2))
      (encPair (encPair encPrenexDNF encUnary) encUnary) encUnary := by
  have hfst := fst (encPair encPrenexDNF encUnary) encUnary
  have hn'' := (nfce_numRounds_polyTime.comp (fst encPrenexDNF encUnary)).comp hfst
  have hm'' := (nfce_termsLen_polyTime.comp (fst encPrenexDNF encUnary)).comp hfst
  have hj' := (snd encPrenexDNF encUnary).comp hfst
  have hbase := unary_add'
    (unary_add' (unary_add' (unary_mul' (const 10) hn'') (const 1))
      (unary_mul' (unary_mul' (const 2) hn'') (unary_add' hn'' (const 1))))
    (unary_mul' (unary_mul' (const 4) hn'') hm'')
  have hjoff := unary_add' (unary_mul' (unary_mul' (const 4) hj') hj') (unary_mul' (const 6) hj')
  exact (unary_add' hbase hjoff).of_enc_eq fun r => congrArg encUnary (by
    simp only [Function.comp_def, nfceULeafBase_eq, nfceFLeafBase_eq])

private theorem computableInPolyTime_nfceLayer3b_node :
    ComputableInPolyTime
      (fun r : (PrenexDNF × ℕ) × ℕ =>
        let z := r.2 / 2
        let b := decide (r.2 % 2 = 1)
        if z = 2 * r.1.2 + 1 then
          NodeSpec.decision (r.1.2 + 2) z
            [nfceUncLeaf r.1.1.numRounds r.1.1.terms.length r.1.2 b 0,
             nfceUncLeaf r.1.1.numRounds r.1.1.terms.length r.1.2 b 1,
             nfceUncLeaf r.1.1.numRounds r.1.1.terms.length r.1.2 b 2]
        else
          NodeSpec.decision (r.1.2 + 2) z
            [nfceKLeaf r.1.1.numRounds r.1.1.terms.length r.1.2 z b 0,
             nfceKLeaf r.1.1.numRounds r.1.1.terms.length r.1.2 z b 1])
      (encPair (encPair encPrenexDNF encUnary) encUnary) encNodeSpec := by
  have hfst := fst (encPair encPrenexDNF encUnary) encUnary
  have hoff := snd (encPair encPrenexDNF encUnary) encUnary
  have hj' := (snd encPrenexDNF encUnary).comp hfst
  have hz := unary_div' hoff (const 2)
  have hb := decide_eq' (unary_mod' hoff (const 2)) (const 1)
  have hubase := computableInPolyTime_nfceLayer3b_hubase
  have huncBase := unary_add'
    (unary_add' hubase (unary_mul' (unary_add' (unary_mul' (const 4) hj') (const 2)) (const 2)))
    (unary_mul' (bool_toUnary.comp hb) (const 3))
  have hkBase := unary_add' hubase
    (unary_mul' (unary_add' (unary_mul' (const 2) hz) (bool_toUnary.comp hb)) (const 2))
  have hunc0 := unary_to_binary.comp (unary_add' huncBase (const 0))
  have hunc1 := unary_to_binary.comp (unary_add' huncBase (const 1))
  have hunc2 := unary_to_binary.comp (unary_add' huncBase (const 2))
  have hk0 := unary_to_binary.comp (unary_add' hkBase (const 0))
  have hk1 := unary_to_binary.comp (unary_add' hkBase (const 1))
  have huncList := (cons encNat).comp (hunc0.prod
    ((cons encNat).comp (hunc1.prod ((cons encNat).comp (hunc2.prod (const []))))))
  have hkList := (cons encNat).comp (hk0.prod ((cons encNat).comp (hk1.prod (const []))))
  have hp := unary_to_binary.comp (unary_add' hj' (const 2))
  have hI := unary_to_binary.comp hz
  have hnode := ComputableInPolyTime.ite
    (decide_eq' hz (unary_add' (unary_mul' (const 2) hj') (const 1)))
    (encNodeSpec_decision_polyTime hp hI huncList)
    (encNodeSpec_decision_polyTime hp hI hkList)
  exact hnode.of_enc_eq fun r => congrArg encNodeSpec (by
    simp only [Function.comp_def, decide_eq_true_eq, nfceUncLeaf_eq, nfceKLeaf_eq])

private theorem computableInPolyTime_nfceLayer3b_round :
    ComputableInPolyTime
      (fun p : PrenexDNF × ℕ => nfceLayer3bRound p.1.numRounds p.1.terms.length p.2)
      (encPair encPrenexDNF encUnary) (encList encNodeSpec) := by
  have hj := snd encPrenexDNF encUnary
  have hround := mapWithInput
    (f := fun (p : PrenexDNF × ℕ) (off : ℕ) =>
      let z := off / 2
      let b := decide (off % 2 = 1)
      if z = 2 * p.2 + 1 then
        NodeSpec.decision (p.2 + 2) z
          [nfceUncLeaf p.1.numRounds p.1.terms.length p.2 b 0,
           nfceUncLeaf p.1.numRounds p.1.terms.length p.2 b 1,
           nfceUncLeaf p.1.numRounds p.1.terms.length p.2 b 2]
      else
        NodeSpec.decision (p.2 + 2) z
          [nfceKLeaf p.1.numRounds p.1.terms.length p.2 z b 0,
           nfceKLeaf p.1.numRounds p.1.terms.length p.2 z b 1])
    (unary_range' (unary_add' (unary_mul' (const 4) hj) (const 4)))
    computableInPolyTime_nfceLayer3b_node
  exact hround.of_enc_eq fun p => congrArg (encList encNodeSpec) (by
    simp only [nfceLayer3bRound_eq])

private theorem flatMap_range_polyTime {f : PrenexDNF → ℕ → List NodeSpec}
    {g : PrenexDNF → List NodeSpec}
    (hf : ComputableInPolyTime (fun p : PrenexDNF × ℕ => f p.1 p.2)
      (encPair encPrenexDNF encUnary) (encList encNodeSpec))
    (heq : ∀ Φ, g Φ = (List.range Φ.numRounds).flatMap (f Φ)) :
    ComputableInPolyTime g encPrenexDNF (encList encNodeSpec) := by
  have hn : ComputableInPolyTime (fun Φ : PrenexDNF => Φ.numRounds) encPrenexDNF encUnary :=
    encPrenexDNF_numRounds_polyTime id'
  exact (flatMapWithInput (unary_range' hn) hf).of_enc_eq fun Φ =>
    congrArg (encList encNodeSpec) (heq Φ)

private theorem computableInPolyTime_nfceLayer3b :
    ComputableInPolyTime (fun Φ : PrenexDNF => nfceLayer3b Φ.numRounds Φ.terms.length)
      encPrenexDNF (encList encNodeSpec) :=
  flatMap_range_polyTime (f := fun Φ => nfceLayer3bRound Φ.numRounds Φ.terms.length)
    computableInPolyTime_nfceLayer3b_round (fun _ => rfl)

private theorem computableInPolyTime_nfceLayer4a :
    ComputableInPolyTime nfceLayer4a encPrenexDNF (encList encNodeSpec) := by
  have hn := nfce_numRounds_polyTime
  have hterms := nfce_terms_polyTime
  have hm := nfce_termsLen_polyTime
  have hfst1 := fst encPrenexDNF encUnary
  have hm' := hm.comp hfst1
  have hfst := fst (encPair encPrenexDNF encUnary) encUnary
  have hk := snd (encPair encPrenexDNF encUnary) encUnary
  have hΦ := hfst1.comp hfst
  have hidx := (snd encPrenexDNF encUnary).comp hfst
  have hz := unary_div' hidx (const 2)
  have hb := decide_eq' (unary_mod' hidx (const 2)) (const 1)
  have ht : ComputableInPolyTime
      (fun p : (PrenexDNF × ℕ) × ℕ => p.1.1.terms.getD p.2 [])
      (encPair (encPair encPrenexDNF encUnary) encUnary) (encList (encPair encUnary encBool)) :=
    (listGetDWithInput (hterms.comp hΦ) hk []).of_enc_eq fun _ => rfl
  have hfals : ComputableInPolyTime
      (fun p : (PrenexDNF × ℕ) × ℕ =>
        litFalsifiesTerm (p.1.2 / 2) (decide (p.1.2 % 2 = 1)) (p.1.1.terms.getD p.2 []))
      (encPair (encPair encPrenexDNF encUnary) encUnary) encBool := by
    have hl := snd (encPair (encPair encPrenexDNF encUnary) encUnary) (encPair encUnary encBool)
    have hp := fst (encPair (encPair encPrenexDNF encUnary) encUnary) (encPair encUnary encBool)
    exact (anyWithInput
      (test := fun (p : (PrenexDNF × ℕ) × ℕ) (l : ℕ × Bool) =>
        decide (l.1 = p.1.2 / 2) && decide (l.2 = !decide (p.1.2 % 2 = 1)))
      ht
      ((bool_and'
        (decide_eq' ((fst encUnary encBool).comp hl) (hz.comp hp))
        (decide_eq' ((snd encUnary encBool).comp hl) (bool_not.comp (hb.comp hp)))).of_enc_eq
        fun _ => rfl)).of_enc_eq fun _ => rfl
  have hzero := computableInPolyTime_nfcePayZero (hn.comp hΦ)
  have hsing := computableInPolyTime_nfcePaySingle (hn.comp hΦ) (const 1) (const (3 : ℚ))
  have hnode := encNodeSpec_leaf_polyTime (ComputableInPolyTime.ite hfals hzero hsing)
  have hinner := mapWithInput
    (f := fun (p : PrenexDNF × ℕ) (k : ℕ) =>
      NodeSpec.leaf
        (if litFalsifiesTerm (p.2 / 2) (decide (p.2 % 2 = 1)) (p.1.terms.getD k []) then
          nfcePayZero p.1.numRounds
        else nfcePaySingle p.1.numRounds 1 3))
    (unary_range' hm') (hnode.of_enc_eq fun _ => rfl)
  exact (flatMapWithInput
    (f := fun Φ idx =>
      (List.range Φ.terms.length).map fun k =>
        NodeSpec.leaf
          (if litFalsifiesTerm (idx / 2) (decide (idx % 2 = 1)) (Φ.terms.getD k []) then
            nfcePayZero Φ.numRounds
          else nfcePaySingle Φ.numRounds 1 3))
    (unary_range' (unary_mul' (const 4) hn)) hinner).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_nfceLayer4b :
    ComputableInPolyTime (fun Φ : PrenexDNF => nfceLayer4b Φ.numRounds)
      encPrenexDNF (encList encNodeSpec) := by
  have hn : ComputableInPolyTime (fun Φ : PrenexDNF => Φ.numRounds) encPrenexDNF encUnary :=
    encPrenexDNF_numRounds_polyTime id'
  have hn' := hn.comp (fst encPrenexDNF encUnary)
  have hj := snd encPrenexDNF encUnary
  have hknowBody : ComputableInPolyTime
      (fun q : (PrenexDNF × ℕ) × ℕ =>
        let b := decide (q.2 % 2 = 1)
        [ NodeSpec.leaf (if b = false then nfcePaySingle q.1.1.numRounds 1 3
            else nfcePayZero q.1.1.numRounds),
          NodeSpec.leaf (if b = true then nfcePaySingle q.1.1.numRounds 1 3
            else nfcePayZero q.1.1.numRounds) ])
      (encPair (encPair encPrenexDNF encUnary) encUnary) (encList encNodeSpec) := by
    have hn'' := hn'.comp (fst (encPair encPrenexDNF encUnary) encUnary)
    have hoff := snd (encPair encPrenexDNF encUnary) encUnary
    have hb := decide_eq' (unary_mod' hoff (const 2)) (const 1)
    have hsing := computableInPolyTime_nfcePaySingle hn'' (const 1) (const (3 : ℚ))
    have hzero := computableInPolyTime_nfcePayZero hn''
    have hn0 := encNodeSpec_leaf_polyTime
      (ComputableInPolyTime.ite (decide_eq' hb (const false)) hsing hzero)
    have hn1 := encNodeSpec_leaf_polyTime
      (ComputableInPolyTime.ite (decide_eq' hb (const true)) hsing hzero)
    exact ((cons encNodeSpec).comp
      (hn0.prod ((cons encNodeSpec).comp (hn1.prod (const []))))).of_enc_eq fun q =>
        congrArg (encList encNodeSpec) (by simp [decide_eq_true_eq])
  have hknow := flatMapWithInput
    (f := fun (p : PrenexDNF × ℕ) (off : ℕ) =>
      let b := decide (off % 2 = 1)
      [ NodeSpec.leaf (if b = false then nfcePaySingle p.1.numRounds 1 3
          else nfcePayZero p.1.numRounds),
        NodeSpec.leaf (if b = true then nfcePaySingle p.1.numRounds 1 3
          else nfcePayZero p.1.numRounds) ])
    (unary_range' (unary_add' (unary_mul' (const 4) hj) (const 2))) hknowBody
  have hunc : ComputableInPolyTime
      (fun p : PrenexDNF × ℕ =>
        [ NodeSpec.leaf (nfcePaySingle p.1.numRounds (p.2 + 2) 2),
          NodeSpec.leaf (nfcePayZero p.1.numRounds),
          NodeSpec.leaf (nfcePayCheck p.1.numRounds p.2),
          NodeSpec.leaf (nfcePayZero p.1.numRounds),
          NodeSpec.leaf (nfcePaySingle p.1.numRounds (p.2 + 2) 2),
          NodeSpec.leaf (nfcePayCheck p.1.numRounds p.2) ])
      (encPair encPrenexDNF encUnary) (encList encNodeSpec) := by
    have hs := encNodeSpec_leaf_polyTime
      (computableInPolyTime_nfcePaySingle hn' (unary_add' hj (const 2)) (const (2 : ℚ)))
    have hz := encNodeSpec_leaf_polyTime (computableInPolyTime_nfcePayZero hn')
    have hc := encNodeSpec_leaf_polyTime (computableInPolyTime_nfcePayCheck hn' hj)
    exact ((cons encNodeSpec).comp (hs.prod
      ((cons encNodeSpec).comp (hz.prod
        ((cons encNodeSpec).comp (hc.prod
          ((cons encNodeSpec).comp (hz.prod
            ((cons encNodeSpec).comp (hs.prod
              ((cons encNodeSpec).comp (hc.prod (const []))))))))))))).of_enc_eq fun _ => rfl
  have hround := (listAppend encNodeSpec).comp (hknow.prod hunc)
  exact (flatMapWithInput (f := fun Φ j => nfceLayer4bRound Φ.numRounds j)
    (unary_range' hn) (hround.of_enc_eq fun _ => rfl)).of_enc_eq fun _ => rfl

/-- `nfceHardInstance` is computable in polynomial time. -/
theorem computableInPolyTime_nfceHardInstance :
    ComputableInPolyTime nfceHardInstance encPrenexDNF encEFGInstance := by
  have hn : ComputableInPolyTime (fun Φ : PrenexDNF => Φ.numRounds) encPrenexDNF encUnary :=
    encPrenexDNF_numRounds_polyTime id'
  have hnodes : ComputableInPolyTime (fun Φ : PrenexDNF => (nfceHardGame Φ).nodes)
      encPrenexDNF (encList encNodeSpec) := by
    have h12 := (listAppend encNodeSpec).comp
      (computableInPolyTime_nfceLayer1.prod computableInPolyTime_nfceLayer2)
    have h123a := (listAppend encNodeSpec).comp (h12.prod computableInPolyTime_nfceLayer3a)
    have h123 := (listAppend encNodeSpec).comp (h123a.prod computableInPolyTime_nfceLayer3b)
    have h1234a := (listAppend encNodeSpec).comp (h123.prod computableInPolyTime_nfceLayer4a)
    have hbody := (listAppend encNodeSpec).comp (h1234a.prod computableInPolyTime_nfceLayer4b)
    exact ((cons encNodeSpec).comp (computableInPolyTime_nfceRootNode.prod hbody)).of_enc_eq
      fun _ => rfl
  have hgame : ComputableInPolyTime nfceHardGame encPrenexDNF encEFG :=
    (encEFG_mk_polyTime (unary_add' hn (const 2)) hnodes).of_enc_eq fun _ => rfl
  have hweights : ComputableInPolyTime
      (fun Φ : PrenexDNF => List.replicate (Φ.numRounds + 2) (1 : ℚ))
      encPrenexDNF (encList encRat) :=
    replicate (unary_add' hn (const 2)) (const (1 : ℚ))
  exact (encEFGInstance_mk_polyTime hgame hweights (const (3 : ℚ))).of_enc_eq fun _ => rfl

/-! ### Theorem 1 (`theo:NFCE-PSPACEh`) -/

/-- **Theorem 1 (`theo:NFCE-PSPACEh`)**: Deciding whether an extensive-form game admits an NFCE
achieving weighted social welfare at least `t` is `PSPACE`-hard. -/
theorem NFCEThreshold_pspaceHard : PSPACEHard encEFGInstance NFCEThreshold := by
  refine TQBFCNF_compl_pspaceHard.trans ?_
  refine ⟨fun x => nfceHardInstance (prenexCNFToDNF x),
    computableInPolyTime_nfceHardInstance.comp computableInPolyTime_prenexCNFToDNF,
    fun x => ?_⟩
  rw [nfceHardInstance_mem_NFCEThreshold_iff (prenexCNFToDNF_wellFormed x),
    prenexCNFToDNF_isTrue_iff x]

end Papers.arxiv_2507_11509
