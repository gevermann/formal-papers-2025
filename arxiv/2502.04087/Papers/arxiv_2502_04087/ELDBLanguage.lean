module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharadwaj, A. Senthil Thilak, "Efficient
   $k$-limited Dominating Broadcasts in Product Graphs", arXiv:2502.04087,
   https://arxiv.org/abs/2502.04087. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2502.04087/README.md.
-/

public import Papers.arxiv_2502_04087.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.ThreeSAT
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Efficient $k$-Limited Broadcast Decision Language and Exact 3-SAT

Formalization of the $k$-ELDB decision language, $\mathrm{NP}$ membership, and Exact 3-SAT
preprocessing for `m.tex` Section 3.2 (under standard Lean
axioms):
- The decision problem `ELDBInstance` (`SimpleGraph.FinGraph × ℕ`), canonical encoding
  `encodeELDB`, decision language `eldbLanguage`, witnesses (`yesWitnessELDB`, `noWitnessELDB`),
  and `eldbLanguage_inNP`.
- Exact 3-SAT (`IsExactSatisfyingAssignment`, `exactThreeSATLanguage`), `HasDistinctClauseVars`,
  and the polynomial-time reduction `threeSATToExactThreeSAT` from `threeSATLanguage` to
  `exactThreeSATLanguage`.

## Source correspondence

- `m.tex` Section 3.2 (`m.tex:597-674`, `Theorem 3.1` / `npc`):
  `ELDBInstance`, `encodeELDB`, `eldbLanguage`, `eldbLanguage_inNP`,
  `IsExactSatisfyingAssignment`, `exactThreeSATLanguage`, `HasDistinctClauseVars`,
  `threeSATToExactThreeSAT`, `threeSATToExactThreeSAT_hasDistinctClauseVars`,
  `threeSATToExactThreeSAT_mem_iff`, `computableInPolyTime_threeSATToExactThreeSAT`.
-/

public section

namespace Papers.arxiv_2502_04087

open Computability SimpleGraph

/-! ### 1. Decision Language, Encoding, and $\mathrm{NP}$ Membership -/

/-- Canonical carrier for $k$-ELDB: a finite simple graph paired with broadcast bound `k : ℕ`. -/
abbrev ELDBInstance : Type := SimpleGraph.FinGraph × ℕ

/-- Canonical bit-and-unary encoding of `(G, k) : ELDBInstance`. -/
noncomputable def encodeELDB : ELDBInstance → List (Bool ⊕ Unit) :=
  encodeProdList SimpleGraph.encodeFinGraph unaryUnit

lemma encodeELDB_def (I : ELDBInstance) :
    encodeELDB I = encodeProdList SimpleGraph.encodeFinGraph unaryUnit I := by rfl

@[simp, grind =] lemma encodeELDB_apply (G : SimpleGraph.FinGraph) (k : ℕ) :
    encodeELDB (G, k) =
      (SimpleGraph.encodeFinGraph G).map Sum.inl ++ (unaryUnit k).map Sum.inr := by
  exact encodeProdList_apply SimpleGraph.encodeFinGraph unaryUnit G k

@[simp, grind =] lemma length_encodeELDB (I : ELDBInstance) :
    (encodeELDB I).length = I.1.1 * I.1.1 + I.2 := by simp [encodeELDB_def]

/-- `encodeELDB` is injective on `ELDBInstance`. -/
theorem encodeELDB_injective : Function.Injective encodeELDB := by
  rintro ⟨G₁, k₁⟩ ⟨G₂, k₂⟩ h
  have hG : SimpleGraph.encodeFinGraph G₁ = SimpleGraph.encodeFinGraph G₂ := by
    simpa [encodeELDB_apply, List.filterMap_append, List.filterMap_map, Function.comp_def] using
      congrArg (List.filterMap Sum.getLeft?) h
  have hk : k₁ = k₂ := by
    simpa [encodeELDB_apply, List.filterMap_append, List.filterMap_map, Function.comp_def] using
      congrArg (fun l : List (Bool ⊕ Unit) ↦ (l.filterMap Sum.getRight?).length) h
  exact Prod.ext (SimpleGraph.encodeFinGraph_injective hG) hk

/-- The canonical $k$-ELDB decision language. -/
def eldbLanguage : Set ELDBInstance := {I | IsKEfficientlyDominatable I.1.2 I.2}

lemma eldbLanguage_def :
    eldbLanguage = {I : ELDBInstance | IsKEfficientlyDominatable I.1.2 I.2} := by rfl

@[simp, grind =] lemma mem_eldbLanguage_iff {I : ELDBInstance} :
    I ∈ eldbLanguage ↔ IsKEfficientlyDominatable I.1.2 I.2 := by rfl

/-- Concrete positive $k$-ELDB witness: $K_2$ with `k = 1`. -/
def yesWitnessELDB : ELDBInstance := (⟨2, ⊤⟩, 1)

/-- Concrete negative $k$-ELDB witness: $K_2$ with `k = 0`. -/
def noWitnessELDB : ELDBInstance := (⟨2, ⊤⟩, 0)

theorem yesWitnessELDB_mem : yesWitnessELDB ∈ eldbLanguage := by
  rw [mem_eldbLanguage_iff, isKEfficientlyDominatable_iff]; dsimp only [yesWitnessELDB]
  refine ⟨fun v ↦ if v = 0 then 1 else 0, isEfficientKLimitedBroadcast_iff.mpr
    ⟨fun v ↦ by fin_cases v <;> simp, fun u ↦ ⟨0, dominatesVertex_iff.mpr ⟨by simp, ?_⟩,
      fun v hv ↦ ?_⟩⟩⟩
  · fin_cases u
    · simp
    · rw [show ((if (0 : Fin 2) = 0 then 1 else 0 : ℕ) : ℕ∞) = 1 by rfl,
        edist_le_one_iff_adj_or_eq]; left; decide
  · dsimp only at hv; rw [dominatesVertex_iff] at hv; fin_cases v <;> simp_all

theorem noWitnessELDB_not_mem : noWitnessELDB ∉ eldbLanguage := by
  dsimp only [noWitnessELDB]; exact not_isKEfficientlyDominatable_zero _

/-- Non-vacuity: `eldbLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_eldbLanguage :
    ∃ I₁ I₂ : ELDBInstance, I₁ ∈ eldbLanguage ∧ I₂ ∉ eldbLanguage :=
  ⟨yesWitnessELDB, noWitnessELDB, yesWitnessELDB_mem, noWitnessELDB_not_mem⟩

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-- Extracting `I.1 : SimpleGraph.FinGraph` from `I : ELDBInstance` is in polynomial time. -/
theorem computableInPolyTime_graph_eldb :
    ComputableInPolyTime encodeELDB SimpleGraph.encodeFinGraph Prod.fst :=
  computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting `I.2 : ℕ` from `I : ELDBInstance` is computable in polynomial time. -/
theorem computableInPolyTime_target_eldb :
    ComputableInPolyTime encodeELDB unaryUnit Prod.snd :=
  computableInPolyTime_snd SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the vertex count `I.1.1 : ℕ` from `I : ELDBInstance` is in polynomial time. -/
theorem computableInPolyTime_numVertices_eldb :
    ComputableInPolyTime encodeELDB unaryUnit (fun I ↦ I.1.1) :=
  (computableInPolyTime_graph_eldb.comp ((computableInPolyTime_length encodeFinGraph).comp
    computableInPolyTime_isqrt_unary)).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]; rw [length_encodeFinGraph, Nat.sqrt_eq]

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_iff {n : ℕ} {G : SimpleGraph (Fin n)} (u x : Fin n) :
    (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD (u.1 * n + x.1) false = true ↔ G.Adj u x := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := n) (fun _ ↦ by simp) _ u.1 x.1 x.2]; simp [u.2, x.2]

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]; congr 1; ext x; simp
  rw [← hlen, show List.range n = (List.finRange n).map Fin.val from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.filter_map, List.length_map]
  exact congrArg List.length (List.filter_congr fun u _ ↦ by simp [u.2])

private def blockCount (w : List Bool) (n idx : ℕ) : ℕ :=
  ((List.range n).filter (fun j ↦ w.getD (idx * n + j) false)).length

private lemma filter_blockDom_eq_one_iff (w : List Bool) (n : ℕ) (u : Fin n)
    (f : Fin n → ℕ) (D : Fin n → Fin n → ℕ)
    (hf : ∀ v (hv : v < n), blockCount w n v = f ⟨v, hv⟩)
    (hd : ∀ v (hv : v < n), blockCount w n (n + u.1 * n + v) = D u ⟨v, hv⟩) :
    ((List.range n).filter (fun v ↦ decide (1 ≤ blockCount w n v) &&
      decide (blockCount w n (n + u.1 * n + v) < n) &&
      decide (blockCount w n (n + u.1 * n + v) ≤ blockCount w n v))).length = 1 ↔
      ∃! v : Fin n, 1 ≤ f v ∧ D u v < n ∧ D u v ≤ f v := by
  have hflt : (List.range n).filter (fun v ↦ decide (1 ≤ blockCount w n v) &&
      decide (blockCount w n (n + u.1 * n + v) < n) &&
      decide (blockCount w n (n + u.1 * n + v) ≤ blockCount w n v)) =
      (List.range n).filter (fun v ↦ if hv : v < n then
        decide (1 ≤ f ⟨v, hv⟩ ∧ D u ⟨v, hv⟩ < n ∧ D u ⟨v, hv⟩ ≤ f ⟨v, hv⟩) else false) :=
    List.filter_congr fun v hv ↦ Bool.eq_iff_iff.mpr
      (by have hvn := List.mem_range.mp hv; simp [hf v hvn, hd v hvn, hvn, and_assoc])
  rw [hflt, count_range_finset_filter n (fun v ↦ decide (1 ≤ f v ∧ D u v < n ∧ D u v ≤ f v)),
    Finset.card_eq_one]
  simp_rw [Finset.eq_singleton_iff_unique_mem, Finset.mem_filter, Finset.mem_univ, true_and,
    decide_eq_true_eq]
  rfl

private lemma poly_blockCount {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fw : α → List Bool} {fn fidx : α → ℕ} (hw : ComputableInPolyTime ea id fw)
    (hn : ComputableInPolyTime ea unaryUnit fn) (hidx : ComputableInPolyTime ea unaryUnit fidx) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ blockCount (fw x) (fn x) (fidx x)) :=
  (hn.count_lt (pgetD (pfst.comp hw) (padd (pmul (pfst.comp hidx) (pfst.comp hn)) psnd))).of_eq
    fun _ ↦ rfl

private lemma count_lt_prefix_length (n val : ℕ) (hval : val ≤ n) :
    ((List.range n).filter (fun j ↦ decide (j < val))).length = val := by
  induction n with
  | zero => simp [show val = 0 by omega]
  | succ n ih =>
    by_cases h : val ≤ n
    · simp [List.range_succ, List.filter_append,
        show decide (n < val) = false by simp; omega, ih h]
    · obtain rfl : val = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun j hj ↦ by simp_all, List.length_range]

private lemma edist_le_blockCount_of_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    {D : Fin n → Fin n → ℕ}
    (hzero : ∀ u v : Fin n, D u v = 0 ↔ u = v)
    (hlip : ∀ u x v : Fin n, G.Adj u x → D u v ≤ D x v + 1)
    (hpred : ∀ u v : Fin n, 0 < D u v → D u v < n → ∃ x : Fin n, G.Adj u x ∧ D u v = D x v + 1) :
    (∀ u v : Fin n, (D u v : ℕ∞) ≤ G.edist u v) ∧
    (∀ d : ℕ, d < n → ∀ u v : Fin n, D u v = d → G.edist u v ≤ d) := by
  have hwalk : ∀ {u v : Fin n} (p : G.Walk u v), D u v ≤ p.length := fun p ↦ by
    induction p with
    | nil => rw [(hzero _ _).mpr rfl]; exact Nat.zero_le _
    | @cons u' w' v' hadj _ ih => have := hlip u' w' v' hadj; simp only [Walk.length_cons]; omega
  refine ⟨fun u v ↦ le_iInf fun p ↦ Nat.cast_le.mpr (hwalk p), fun d ↦ ?_⟩
  induction d with
  | zero => intro _ u v hd; rw [(hzero u v).mp hd]; simp
  | succ d ih =>
    intro hdn u v hd; obtain ⟨x, hadj, _⟩ := hpred u v (by omega) (hd ▸ hdn)
    have hdx := ih (by omega) x v (by omega)
    exact SimpleGraph.edist_triangle.trans (by
      rw [edist_eq_one_iff_adj.mpr hadj, add_comm 1 (G.edist x v)]
      exact_mod_cast (add_le_add_left hdx 1))

/-- `eldbLanguage` belongs to `InNP encodeELDB`. -/
theorem eldbLanguage_inNP : InNP encodeELDB eldbLanguage := by
  let enc := encodeProdList encodeELDB (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit; let encUV := encodeProdList encU unaryUnit
  let encUVX := encodeProdList encUV unaryUnit
  have hbits : ComputableInPolyTime enc id (fun p : ELDBInstance × List Bool ↦
      encodeFinGraph p.1.1) := (pfst.comp computableInPolyTime_graph_eldb).comp
    ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hn : ComputableInPolyTime enc unaryUnit (fun p : ELDBInstance × List Bool ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices_eldb
  have hk : ComputableInPolyTime enc unaryUnit (fun p : ELDBInstance × List Bool ↦ p.1.2) :=
    pfst.comp computableInPolyTime_target_eldb
  have hw : ComputableInPolyTime enc id (fun p : ELDBInstance × List Bool ↦ p.2) := psnd
  have hchkLen := peq (hw.comp (computableInPolyTime_length id)) (pmul (padd hn (pmul hn hn)) hn)
  have hchkF :=
    hn.forall_lt (ple (poly_blockCount (pfst.comp hw) (pfst.comp hn) psnd) (pfst.comp hk))
  let hnUV : ComputableInPolyTime encUV unaryUnit (fun q ↦ q.1.1.1.1.1) :=
    pfst.comp (pfst.comp hn)
  let hwUV : ComputableInPolyTime encUV id (fun q ↦ q.1.1.2) := pfst.comp (pfst.comp hw)
  let huUV : ComputableInPolyTime encUV unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hdUV := poly_blockCount hwUV hnUV (padd (padd hnUV (pmul huUV hnUV)) psnd)
  have hchkZero :=
    hn.forall_lt ((pfst.comp hn).forall_lt ((peq hdUV (pconst 0)).beq_bool (peq huUV psnd)))
  let hnX : ComputableInPolyTime encUVX unaryUnit (fun q ↦ q.1.1.1.1.1.1) := pfst.comp hnUV
  let hwX : ComputableInPolyTime encUVX id (fun q ↦ q.1.1.1.2) := pfst.comp hwUV
  let huX : ComputableInPolyTime encUVX unaryUnit (fun q ↦ q.1.1.2) := pfst.comp huUV
  let hvX : ComputableInPolyTime encUVX unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hadjX := pgetD ((pfst.comp (pfst.comp pfst)).comp hbits) (padd (pmul huX hnX) psnd)
  have hduvX := poly_blockCount hwX hnX (padd (padd hnX (pmul huX hnX)) hvX)
  have hdxvX := poly_blockCount hwX hnX (padd (padd hnX (pmul psnd hnX)) hvX)
  have hchkLip := hn.forall_lt ((pfst.comp hn).forall_lt ((pfst.comp (pfst.comp hn)).forall_lt
    (hadjX.not.or (ple hduvX (padd hdxvX (pconst 1))))))
  have hchkPred := hn.forall_lt ((pfst.comp hn).forall_lt
    (((plt (pconst 0) hdUV).and (plt hdUV hnUV)).not.or
      (hnUV.exists_lt (hadjX.and (peq hduvX (padd hdxvX (pconst 1)))))))
  have hfV := poly_blockCount hwUV hnUV psnd
  have hchkDom := hn.forall_lt (peq ((pfst.comp hn).count_lt
    (((ple (pconst 1) hfV).and (plt hdUV hnUV)).and (ple hdUV hfV))) (pconst 1))
  refine inNP_iff.mpr ⟨Polynomial.X ^ 2 + Polynomial.X, _,
    (hchkLen.and hchkF).and ((hchkZero.and hchkLip).and (hchkPred.and hchkDom)), fun I ↦ ?_⟩
  rcases I with ⟨⟨n, G⟩, k⟩
  simp only [mem_eldbLanguage_iff, isKEfficientlyDominatable_iff,
    isEfficientKLimitedBroadcast_iff, dominatesVertex_iff, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq, Function.comp_apply, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, length_encodeELDB]
  constructor
  · rintro ⟨f, hfb, hfu⟩
    let f' : Fin n → ℕ := fun v ↦ min (f v) n
    let D : Fin n → Fin n → ℕ := fun u v ↦
      let _ := Classical.propDecidable; if G.Reachable u v then G.dist u v else n
    let val (idx : ℕ) : ℕ := if hidx : idx < n then f' ⟨idx, hidx⟩ else let m := idx - n
      if huv : m / n < n ∧ m % n < n then D ⟨m / n, huv.1⟩ ⟨m % n, huv.2⟩ else 0
    let w : List Bool := (List.range (n + n * n)).flatMap fun idx ↦
      (List.range n).map fun j ↦ decide (j < val idx)
    have hlen_in : ∀ idx, ((List.range n).map fun j ↦ decide (j < val idx)).length = n := by simp
    have hw_len : w.length = (n + n * n) * n := by
      rw [List.length_flatMap, List.map_congr_left (fun idx _ ↦ hlen_in idx),
        List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
    have hw_bound : w.length ≤ (n * n + k) ^ 2 + (n * n + k) := by
      rw [hw_len, Nat.add_mul, sq]
      nlinarith [Nat.le_mul_self n, Nat.mul_le_mul_left (n * n) (Nat.le_mul_self n)]
    have hD_lt : ∀ u v : Fin n, G.Reachable u v → G.dist u v < n := fun u v hr ↦ by
      obtain ⟨p, hp, hl⟩ := hr.exists_path_of_dist; simpa [hl] using hp.length_lt
    have hbc_eq : ∀ idx, idx < n + n * n → blockCount w n idx = val idx := fun idx hidx ↦ by
      have hvl : val idx ≤ n := by
        dsimp only [val, D]; split_ifs with hi huv hr <;>
          first | exact min_le_right _ _ | exact (hD_lt _ _ hr).le | omega
      have hflt : (List.range n).filter (fun j ↦ w.getD (idx * n + j) false) =
          (List.range n).filter (fun j ↦ decide (j < val idx)) := List.filter_congr fun j hj ↦ by
        have hjn := List.mem_range.mp hj
        rw [List.getD_eq_getElem?_getD, getElem?_flatMap_const (m := n) hlen_in _ idx j hjn]
        simp [hidx, hjn]
      rw [blockCount, hflt, count_lt_prefix_length n (val idx) hvl]
    have hf_eq : ∀ v (hv : v < n), blockCount w n v = f' ⟨v, hv⟩ := fun v hv ↦ by
      rw [hbc_eq v (by omega)]; simp [val, hv]
    have hd_eq : ∀ u (hu : u < n) v (hv : v < n),
        blockCount w n (n + u * n + v) = D ⟨u, hu⟩ ⟨v, hv⟩ := fun u hu v hv ↦ by
      rw [hbc_eq _ (by nlinarith)]
      have hm : n + u * n + v - n = v + n * u := by rw [Nat.mul_comm u n]; omega
      have hdiv : (n + u * n + v - n) / n = u := by
        rw [hm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hv, zero_add]
      have hmod : (n + u * n + v - n) % n = v := by
        rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
      simp [val, show ¬ (n + u * n + v < n) by omega, hdiv, hmod, hu, hv]
    have hdom_iff : ∀ u v : Fin n,
        (1 ≤ f' v ∧ D u v < n ∧ D u v ≤ f' v) ↔ 1 ≤ f v ∧ G.edist u v ≤ f v := fun u v ↦ by
      dsimp only [f', D]; refine ⟨?_, fun ⟨hf1, hdist⟩ ↦ ?_⟩
      · rintro ⟨hf1, hd_lt, hd_le⟩; split_ifs at hd_lt hd_le with hr
        · exact ⟨hf1.trans (min_le_left _ _), hr.coe_dist_eq_edist ▸
            Nat.cast_le.mpr (hd_le.trans (min_le_left _ _))⟩
        · omega
      · have hr := reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdist)
        have hlt := hD_lt u v hr
        have hdle : G.dist u v ≤ f v := Nat.cast_le.mp (hr.coe_dist_eq_edist.symm ▸ hdist)
        have hn1 : 1 ≤ n := by have := u.2; omega
        simp [hr, hlt, hf1, hn1, le_min hdle hlt.le]
    refine ⟨w, hw_bound, ⟨hw_len, fun v hv ↦ by
        rw [hf_eq v hv]; exact (min_le_left _ _).trans (hfb _)⟩,
      ⟨fun u hu v hv ↦ ?_, fun u hu v hv x hx ↦ ?_⟩, ⟨fun u hu v hv ↦ ?_, fun u hu ↦ ?_⟩⟩
    · simp only [hd_eq u hu v hv, D]; split_ifs with hr
      · simp [hr.dist_eq_zero_iff, Fin.ext_iff]
      · simp [show n ≠ 0 by omega, show u ≠ v from fun huv ↦ hr (huv ▸ Reachable.refl _)]
    · by_cases hadj : (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD (u * n + x) false = true
      · right; have hadjG := (encodeFinGraph_getD_iff ⟨u, hu⟩ ⟨x, hx⟩).mp hadj
        simp only [hd_eq u hu v hv, hd_eq x hx v hv, D]; split_ifs with h1 h2 h2
        · have htri := SimpleGraph.edist_triangle (G := G) (u := ⟨u, hu⟩)
            (v := ⟨x, hx⟩) (w := ⟨v, hv⟩)
          rw [edist_eq_one_iff_adj.mpr hadjG, ← h1.coe_dist_eq_edist, ← h2.coe_dist_eq_edist,
            add_comm] at htri; exact_mod_cast htri
        · exact (hD_lt _ _ h1).le.trans (Nat.le_succ n)
        · exact absurd (hadjG.reachable.trans h2) h1
        · exact Nat.le_succ n
      · exact Or.inl (Bool.eq_false_iff.mpr hadj)
    · by_cases hcond : 0 < blockCount w n (n + u * n + v) ∧ blockCount w n (n + u * n + v) < n
      · right; rcases hcond with ⟨hpos, hlt⟩
        simp only [hd_eq u hu v hv, D] at hpos hlt; split_ifs at hpos hlt with hr
        · obtain ⟨p, _, hl⟩ := hr.exists_path_of_dist; cases p with
          | nil => simp at hpos
          | @cons _ x _ hadjG q =>
            have hrx := q.reachable
            have hq : q.length = G.dist x ⟨v, hv⟩ := by
              have h1 := dist_le q
              have htri := SimpleGraph.edist_triangle (G := G) (u := ⟨u, hu⟩) (v := x)
                (w := ⟨v, hv⟩)
              rw [edist_eq_one_iff_adj.mpr hadjG, ← hr.coe_dist_eq_edist,
                ← hrx.coe_dist_eq_edist, add_comm] at htri
              have h2 : G.dist ⟨u, hu⟩ ⟨v, hv⟩ ≤ G.dist x ⟨v, hv⟩ + 1 := by exact_mod_cast htri
              simp only [Walk.length_cons] at hl; omega
            refine ⟨x.1, x.2, (encodeFinGraph_getD_iff ⟨u, hu⟩ x).mpr hadjG, ?_⟩
            simp [hd_eq u hu v hv, hd_eq x.1 x.2 v hv, D, hr, hrx, ← hl, hq]
        · omega
      · exact Or.inl (by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]; omega)
    · rw [filter_blockDom_eq_one_iff w n ⟨u, hu⟩ f' D hf_eq (fun v hv ↦ hd_eq u hu v hv)]
      obtain ⟨v₀, hv₀, huniq⟩ := hfu ⟨u, hu⟩
      exact ⟨v₀, (hdom_iff _ _).mpr hv₀, fun v hv ↦ huniq v ((hdom_iff _ _).mp hv)⟩
  · rintro ⟨w, _, ⟨_, hf_le⟩, ⟨hzero, hlip⟩, ⟨hpred, hdom⟩⟩
    let f : Fin n → ℕ := fun v ↦ blockCount w n v.1
    let D : Fin n → Fin n → ℕ := fun u v ↦ blockCount w n (n + u.1 * n + v.1)
    have hD := edist_le_blockCount_of_spec (G := G) (D := D)
      (fun u v ↦ by simpa [D, Fin.ext_iff] using hzero u.1 u.2 v.1 v.2)
      (fun u x v hadj ↦ (hlip u.1 u.2 v.1 v.2 x.1 x.2).elim
        (fun hbot ↦ absurd ((encodeFinGraph_getD_iff u x).mpr hadj)
          (Bool.eq_false_iff.mp hbot)) id)
      (fun u v hpos hlt ↦ (hpred u.1 u.2 v.1 v.2).elim
        (fun hb ↦ absurd hb (by simp [D, hpos, hlt]))
        fun ⟨x, hx, hadj, heq⟩ ↦ ⟨⟨x, hx⟩, (encodeFinGraph_getD_iff u ⟨x, hx⟩).mp hadj, heq⟩)
    have hdom_iff (u v : Fin n) :
        (1 ≤ f v ∧ D u v < n ∧ D u v ≤ f v) ↔ 1 ≤ f v ∧ G.edist u v ≤ f v :=
      ⟨fun ⟨h1, hlt, hle⟩ ↦ ⟨h1, (hD.2 (D u v) hlt u v rfl).trans (Nat.cast_le.mpr hle)⟩,
        fun ⟨h1, hd⟩ ↦ by
          have hr := reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hd)
          obtain ⟨p, hp, hl⟩ := hr.exists_path_of_dist
          have hlt : G.edist u v < n :=
            hr.coe_dist_eq_edist ▸ (by exact_mod_cast (by simpa [hl] using hp.length_lt))
          exact ⟨h1, Nat.cast_lt.mp ((hD.1 u v).trans_lt hlt),
            Nat.cast_le.mp ((hD.1 u v).trans hd)⟩⟩
    refine ⟨f, fun v ↦ hf_le v.1 v.2, fun u ↦ ?_⟩
    have hc := hdom u.1 u.2
    rw [filter_blockDom_eq_one_iff w n u f D (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)] at hc
    obtain ⟨v₀, hv₀, huniq⟩ := hc
    exact ⟨v₀, (hdom_iff _ _).mp hv₀, fun v hv ↦ huniq v ((hdom_iff _ _).mpr hv)⟩

/-! ### 2. Exact 3-SAT and Reduction from 3-SAT -/

/-- Truth assignment `τ` **exactly satisfies** `Φ` if each clause has **exactly one**
true literal. -/
def IsExactSatisfyingAssignment (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) : Prop :=
  ∀ c ∈ Φ.clauses,
    (τ c.1.1 = c.1.2 ∧ τ c.2.1.1 ≠ c.2.1.2 ∧ τ c.2.2.1 ≠ c.2.2.2) ∨
    (τ c.1.1 ≠ c.1.2 ∧ τ c.2.1.1 = c.2.1.2 ∧ τ c.2.2.1 ≠ c.2.2.2) ∨
    (τ c.1.1 ≠ c.1.2 ∧ τ c.2.1.1 ≠ c.2.1.2 ∧ τ c.2.2.1 = c.2.2.2)

lemma isExactSatisfyingAssignment_def (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    IsExactSatisfyingAssignment Φ τ = (∀ c ∈ Φ.clauses,
      (τ c.1.1 = c.1.2 ∧ τ c.2.1.1 ≠ c.2.1.2 ∧ τ c.2.2.1 ≠ c.2.2.2) ∨
      (τ c.1.1 ≠ c.1.2 ∧ τ c.2.1.1 = c.2.1.2 ∧ τ c.2.2.1 ≠ c.2.2.2) ∨
      (τ c.1.1 ≠ c.1.2 ∧ τ c.2.1.1 ≠ c.2.1.2 ∧ τ c.2.2.1 = c.2.2.2)) := by rfl

@[simp, grind =] lemma isExactSatisfyingAssignment_iff {Φ : ThreeSATInstance}
    {τ : Fin Φ.numVars → Bool} : IsExactSatisfyingAssignment Φ τ ↔ ∀ c ∈ Φ.clauses,
      (τ c.1.1 = c.1.2 ∧ τ c.2.1.1 ≠ c.2.1.2 ∧ τ c.2.2.1 ≠ c.2.2.2) ∨
      (τ c.1.1 ≠ c.1.2 ∧ τ c.2.1.1 = c.2.1.2 ∧ τ c.2.2.1 ≠ c.2.2.2) ∨
      (τ c.1.1 ≠ c.1.2 ∧ τ c.2.1.1 ≠ c.2.1.2 ∧ τ c.2.2.1 = c.2.2.2) := by rfl

/-- The Exact 3-SAT decision language over `ThreeSATInstance`. -/
def exactThreeSATLanguage : Set ThreeSATInstance :=
  {Φ | ∃ τ : Fin Φ.numVars → Bool, IsExactSatisfyingAssignment Φ τ}

lemma exactThreeSATLanguage_def : exactThreeSATLanguage =
    {Φ : ThreeSATInstance | ∃ τ : Fin Φ.numVars → Bool, IsExactSatisfyingAssignment Φ τ} := by rfl

@[simp, grind =] lemma mem_exactThreeSATLanguage_iff {Φ : ThreeSATInstance} :
    Φ ∈ exactThreeSATLanguage ↔
      ∃ τ : Fin Φ.numVars → Bool, IsExactSatisfyingAssignment Φ τ := by rfl

/-- Every clause of `Φ` contains three pairwise distinct variable indices. -/
def HasDistinctClauseVars (Φ : ThreeSATInstance) : Prop :=
  ∀ c ∈ Φ.clauses, c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1

lemma hasDistinctClauseVars_def (Φ : ThreeSATInstance) : HasDistinctClauseVars Φ =
    (∀ c ∈ Φ.clauses, c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1) := by rfl

@[simp, grind =] lemma hasDistinctClauseVars_iff {Φ : ThreeSATInstance} :
    HasDistinctClauseVars Φ ↔
      ∀ c ∈ Φ.clauses, c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1 := by rfl

private def exactClauseTriple (n m j : ℕ) (hj : j < m) (c : ThreeSATClause n) :
    List (ThreeSATClause (n + 4 * m)) :=
  let liftLit : ThreeSATLiteral n → ThreeSATLiteral (n + 4 * m) := fun l ↦
    (⟨l.1.1, lt_of_lt_of_le l.1.2 (Nat.le_add_right _ _)⟩, l.2)
  let a : ThreeSATLiteral (n + 4 * m) := (⟨n + 4 * j, by omega⟩, true)
  let b : ThreeSATLiteral (n + 4 * m) := (⟨n + 4 * j + 1, by omega⟩, true)
  let cV : ThreeSATLiteral (n + 4 * m) := (⟨n + 4 * j + 2, by omega⟩, true)
  let d : ThreeSATLiteral (n + 4 * m) := (⟨n + 4 * j + 3, by omega⟩, true)
  [(((liftLit c.1).1, !(liftLit c.1).2), a, b), (liftLit c.2.1, b, cV),
    (((liftLit c.2.2).1, !(liftLit c.2.2).2), cV, d)]

/-- Reduction from `threeSATLanguage` to `exactThreeSATLanguage`, mapping each clause
`(L₁, L₂, L₃)` at index `j` to `(¬L₁, a_j, b_j) ∧ (L₂, b_j, c_j) ∧ (¬L₃, c_j, d_j)`. -/
def threeSATToExactThreeSAT (Φ : ThreeSATInstance) : ThreeSATInstance :=
  ⟨Φ.numVars + 4 * Φ.clauses.length,
    (List.finRange Φ.clauses.length).flatMap fun j ↦
      exactClauseTriple Φ.numVars Φ.clauses.length j.1 j.2 (Φ.clauses[j.1]'j.2)⟩

@[simp, grind =] lemma threeSATToExactThreeSAT_numVars (Φ : ThreeSATInstance) :
    (threeSATToExactThreeSAT Φ).numVars = Φ.numVars + 4 * Φ.clauses.length := by rfl

@[simp, grind =] lemma threeSATToExactThreeSAT_numClauses (Φ : ThreeSATInstance) :
    (threeSATToExactThreeSAT Φ).clauses.length = 3 * Φ.clauses.length := by
  have hlen : ∀ j : Fin Φ.clauses.length,
      (exactClauseTriple Φ.numVars Φ.clauses.length j.1 j.2 (Φ.clauses[j.1]'j.2)).length = 3 :=
    fun _ ↦ rfl
  dsimp only [threeSATToExactThreeSAT]
  rw [List.length_flatMap, List.map_congr_left (fun j _ ↦ hlen j), List.map_const',
    List.sum_replicate, List.length_finRange, smul_eq_mul, mul_comm]

/-- Every output clause of `threeSATToExactThreeSAT Φ` has pairwise distinct variables. -/
theorem threeSATToExactThreeSAT_hasDistinctClauseVars (Φ : ThreeSATInstance) :
    HasDistinctClauseVars (threeSATToExactThreeSAT Φ) := by
  rw [hasDistinctClauseVars_iff]; intro cl hcl
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp (hcl : cl ∈ (List.finRange Φ.clauses.length).flatMap _)
  have hv1 := (Φ.clauses[j.1]'j.2).1.1.2; have hv2 := (Φ.clauses[j.1]'j.2).2.1.1.2
  have hv3 := (Φ.clauses[j.1]'j.2).2.2.1.2
  have fne : ∀ {a b : Fin (Φ.numVars + 4 * Φ.clauses.length)}, a.1 ≠ b.1 → a ≠ b :=
    fun h hab ↦ h (congrArg Fin.val hab)
  dsimp only [exactClauseTriple] at hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact ⟨fne (by dsimp; omega), fne (by dsimp; omega), fne (by dsimp; omega)⟩
  · rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨fne (by dsimp; omega), fne (by dsimp; omega), fne (by dsimp; omega)⟩
    · rcases List.mem_singleton.mp hj with rfl
      exact ⟨fne (by dsimp; omega), fne (by dsimp; omega), fne (by dsimp; omega)⟩

private def exactlyOneTrue (x y z : Bool) : Bool :=
  (x && !y && !z) || (!x && y && !z) || (!x && !y && z)

private lemma exactClauseTriple_bool_check (l1 l2 l3 : Bool) (h : (l1 || l2 || l3) = true) :
    exactlyOneTrue (!l1) (l1 && l2) (l1 && !l2) = true ∧
    exactlyOneTrue l2 (l1 && !l2) (!l1 && !l2) = true ∧
    exactlyOneTrue (!l3) (!l1 && !l2) ((l1 || l2) && l3) = true := by
  revert h; cases l1 <;> cases l2 <;> cases l3 <;> decide

private lemma exactlyOneTrue_iff (b1 b2 b3 : Bool) :
    exactlyOneTrue b1 b2 b3 = true ↔
      (b1 = true ∧ b2 ≠ true ∧ b3 ≠ true) ∨ (b1 ≠ true ∧ b2 = true ∧ b3 ≠ true) ∨
      (b1 ≠ true ∧ b2 ≠ true ∧ b3 = true) := by cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Soundness and completeness of `threeSATToExactThreeSAT`. -/
theorem threeSATToExactThreeSAT_mem_iff (Φ : ThreeSATInstance) :
    threeSATToExactThreeSAT Φ ∈ exactThreeSATLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_exactThreeSATLanguage_iff, mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  constructor
  · rintro ⟨τ', hτ'⟩; rw [isExactSatisfyingAssignment_iff] at hτ'
    refine ⟨fun v ↦ τ' ⟨v.1, lt_of_lt_of_le v.2 (Nat.le_add_right _ _)⟩, fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hmem : ∀ cl ∈ exactClauseTriple Φ.numVars Φ.clauses.length j hj (Φ.clauses[j]'hj),
        cl ∈ (threeSATToExactThreeSAT Φ).clauses := fun cl hcl ↦
      List.mem_flatMap.mpr ⟨⟨j, hj⟩, List.mem_finRange _, hcl⟩
    have h1 := hτ' _ (hmem _ (List.mem_cons_self ..))
    have h2 := hτ' _ (hmem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have h3 := hτ' _ (hmem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    rw [ThreeSATClause.satisfies_iff]; by_contra hunsat; push Not at hunsat
    rcases hunsat with ⟨hn1, hn2, hn3⟩
    have hl1 : τ' ⟨(Φ.clauses[j]'hj).1.1.1, lt_of_lt_of_le (Φ.clauses[j]'hj).1.1.2
        (Nat.le_add_right _ _)⟩ = !((Φ.clauses[j]'hj).1.2) := by
      cases h : (Φ.clauses[j]'hj).1.2 <;> simp_all
    have hl3 : τ' ⟨(Φ.clauses[j]'hj).2.2.1.1, lt_of_lt_of_le (Φ.clauses[j]'hj).2.2.1.2
        (Nat.le_add_right _ _)⟩ = !((Φ.clauses[j]'hj).2.2.2) := by
      cases h : (Φ.clauses[j]'hj).2.2.2 <;> simp_all
    dsimp only [exactClauseTriple] at h1 h2 h3; tauto
  · rintro ⟨τ, hτ⟩
    let evalLit (j : ℕ) (hj : j < Φ.clauses.length) : Fin 3 → Bool
      | 0 => decide (τ (Φ.clauses[j]'hj).1.1 = (Φ.clauses[j]'hj).1.2)
      | 1 => decide (τ (Φ.clauses[j]'hj).2.1.1 = (Φ.clauses[j]'hj).2.1.2)
      | 2 => decide (τ (Φ.clauses[j]'hj).2.2.1 = (Φ.clauses[j]'hj).2.2.2)
    let auxVal (j : ℕ) (hj : j < Φ.clauses.length) : ℕ → Bool
      | 0 => evalLit j hj 0 && evalLit j hj 1 | 1 => evalLit j hj 0 && !evalLit j hj 1
      | 2 => !evalLit j hj 0 && !evalLit j hj 1
      | _ => (evalLit j hj 0 || evalLit j hj 1) && evalLit j hj 2
    let τ' : Fin (Φ.numVars + 4 * Φ.clauses.length) → Bool := fun v ↦
      if hv : v.1 < Φ.numVars then τ ⟨v.1, hv⟩
      else let j := (v.1 - Φ.numVars) / 4
        if hj : j < Φ.clauses.length then auxVal j hj ((v.1 - Φ.numVars) % 4) else false
    refine ⟨τ', isExactSatisfyingAssignment_iff.mpr fun cl hcl ↦ ?_⟩
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp
      (hcl : cl ∈ (List.finRange Φ.clauses.length).flatMap _)
    have hsat := ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[j.1]'j.2) (List.getElem_mem j.2))
    have hdisj : (evalLit j.1 j.2 0 || evalLit j.1 j.2 1 || evalLit j.1 j.2 2) = true := by
      rcases hsat with h | h | h <;> simp [evalLit, h]
    have hchk := exactClauseTriple_bool_check _ _ _ hdisj
    have hv1 := (Φ.clauses[j.1]'j.2).1.1.2; have hv2 := (Φ.clauses[j.1]'j.2).2.1.1.2
    have hv3 := (Φ.clauses[j.1]'j.2).2.2.1.2
    have hvar : ∀ (v : Fin Φ.numVars) (h : v.1 < Φ.numVars + 4 * Φ.clauses.length),
        τ' ⟨v.1, h⟩ = τ v := fun v _ ↦ by simp [τ', v.2]
    have haux : ∀ (r : ℕ) (hr : r < 4)
        (h : Φ.numVars + 4 * j.1 + r < Φ.numVars + 4 * Φ.clauses.length),
        τ' ⟨Φ.numVars + 4 * j.1 + r, h⟩ = auxVal j.1 j.2 r := fun r hr _ ↦ by
      simp [τ', show ¬ (Φ.numVars + 4 * j.1 + r < Φ.numVars) by omega,
        show (Φ.numVars + 4 * j.1 + r - Φ.numVars) / 4 = j.1 by omega,
        show (Φ.numVars + 4 * j.1 + r - Φ.numVars) % 4 = r by omega, j.2]
    have hb : ∀ x b : Bool,
        ((!decide (x = b)) = true ↔ x = !b) ∧ ((!decide (x = b)) = false ↔ x ≠ !b) :=
      fun x b ↦ by cases x <;> cases b <;> decide
    have ha0 : τ' ⟨Φ.numVars + 4 * j.1, by omega⟩ = auxVal j.1 j.2 0 := by
      simpa using haux 0 (by omega) (by omega)
    have ha1 := haux 1 (by omega) (by omega)
    have ha2 := haux 2 (by omega) (by omega)
    have ha3 := haux 3 (by omega) (by omega)
    dsimp only [exactClauseTriple] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · simpa only [hvar, ha0, ha1, auxVal, evalLit, hb, Bool.not_eq_true, ne_eq] using
        (exactlyOneTrue_iff ..).mp hchk.1
    · rcases List.mem_cons.mp hj with rfl | hj
      · simpa only [hvar, ha1, ha2, auxVal, evalLit, decide_eq_true_eq,
          decide_eq_false_iff_not, ne_eq] using (exactlyOneTrue_iff ..).mp hchk.2.1
      · rcases List.mem_singleton.mp hj with rfl
        simpa only [hvar, ha2, ha3, auxVal, evalLit, hb, Bool.not_eq_true, ne_eq] using
          (exactlyOneTrue_iff ..).mp hchk.2.2

private lemma list_flatMap_flatMap {α β γ : Type*} (L : List α) (f : α → List β)
    (g : β → List γ) : (L.flatMap f).flatMap g = L.flatMap (fun a ↦ (f a).flatMap g) := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) : (List.finRange n).flatMap f = (List.range n).flatMap g := by
  rw [← show (List.finRange n).map Fin.val = List.range n from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private def encodeExactClauseChunk (Φ : ThreeSATInstance) (j : ℕ) : List Bool :=
  let n := Φ.numVars; let e := encodeUnaryNat
  e (clauseLit1Var Φ j) ++ e (if !(clauseLit1Pol Φ j) then 1 else 0) ++
    e (n + 4 * j) ++ e 1 ++ e (n + 4 * j + 1) ++ e 1 ++
  e (clauseLit2Var Φ j) ++ e (if clauseLit2Pol Φ j then 1 else 0) ++
    e (n + 4 * j + 1) ++ e 1 ++ e (n + 4 * j + 2) ++ e 1 ++
  e (clauseLit3Var Φ j) ++ e (if !(clauseLit3Pol Φ j) then 1 else 0) ++
    e (n + 4 * j + 2) ++ e 1 ++ e (n + 4 * j + 3) ++ e 1

/-- `threeSATToExactThreeSAT` is computable in polynomial time under `encodeThreeSAT`. -/
theorem computableInPolyTime_threeSATToExactThreeSAT :
    ComputableInPolyTime encodeThreeSAT encodeThreeSAT threeSATToExactThreeSAT := by
  let enc1 := encodeProdList encodeThreeSAT unaryUnit
  have hn := computableInPolyTime_numVars_threeSAT
  have hm := computableInPolyTime_numClauses_threeSAT
  have hNV := (padd hn (pmul (pconst 4) hm)).comp computableInPolyTime_encodeUnaryNat
  let eU {f : ThreeSATInstance × ℕ → ℕ} (hf : ComputableInPolyTime enc1 unaryUnit f) :=
    hf.comp computableInPolyTime_encodeUnaryNat
  let eB {f : ThreeSATInstance × ℕ → Bool} (hf : ComputableInPolyTime enc1 encodeBool f) :=
    (ComputableInPolyTime.ite hf (pconst (1 : ℕ)) (pconst (0 : ℕ))).comp
      computableInPolyTime_encodeUnaryNat
  have hbase := padd (pfst.comp hn) (pmul (pconst 4) psnd)
  have he1 := pconst (eb := (id : List Bool → List Bool)) (ea := enc1) (encodeUnaryNat 1)
  let mkC (hv : ThreeSATInstance × ℕ → ℕ) (hp : ThreeSATInstance × ℕ → Bool) (r₁ r₂ : ℕ)
      (h1 : ComputableInPolyTime enc1 unaryUnit hv)
      (h2 : ComputableInPolyTime enc1 encodeBool hp) :=
    papp (papp (papp (papp (papp (eU h1) (eB h2))
      (eU (padd hbase (pconst r₁)))) he1) (eU (padd hbase (pconst r₂)))) he1
  have hc1 :=
    mkC _ _ 0 1 computableInPolyTime_clauseLit1Var computableInPolyTime_clauseLit1Pol.not
  have hc2 := mkC _ _ 1 2 computableInPolyTime_clauseLit2Var computableInPolyTime_clauseLit2Pol
  have hc3 :=
    mkC _ _ 2 3 computableInPolyTime_clauseLit3Var computableInPolyTime_clauseLit3Pol.not
  have hchunk : ComputableInPolyTime enc1 id (fun p ↦ encodeExactClauseChunk p.1 p.2) :=
    (papp (papp hc1 hc2) hc3).of_eq fun ⟨Φ, j⟩ ↦ by
      simp [encodeExactClauseChunk, List.append_assoc]
  refine (papp hNV (hm.build_flatMap_bool hchunk)).of_encode_eq fun Φ ↦ ?_
  rw [encodeThreeSAT_def]; congr 1; dsimp only [threeSATToExactThreeSAT]
  rw [list_flatMap_flatMap]
  refine flatMap_finRange_eq_range Φ.clauses.length _ _ fun j ↦ ?_
  simp only [exactClauseTriple, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    encodeExactClauseChunk, clauseLit1Var_of_lt j.2, clauseLit1Pol_of_lt j.2,
    clauseLit2Var_of_lt j.2, clauseLit2Pol_of_lt j.2, clauseLit3Var_of_lt j.2,
    clauseLit3Pol_of_lt j.2, List.append_assoc]
  cases (Φ.clauses[j.1]'j.2).1.2 <;> cases (Φ.clauses[j.1]'j.2).2.1.2 <;>
    cases (Φ.clauses[j.1]'j.2).2.2.2 <;> rfl

end Papers.arxiv_2502_04087
