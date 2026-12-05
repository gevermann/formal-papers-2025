module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "The theory of reachability
   in trace-pushdown systems", arXiv:2507.15733, https://arxiv.org/abs/2507.15733, DOI:
   https://doi.org/10.46298/fi.16091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15733.FinTPDS
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.Linarith

/-!
# coNP-Hardness of Loop-Connectedness for Saturated tPDSs

This module formalizes the **Proposition** in Section 2.2 of Dietrich Kuske,
*The theory of reachability in trace-pushdown systems* (`arXiv:2507.15733`,
`main.tex`, lines 554–583): deciding whether a given saturated tPDS
is loop-connected is coNP-hard (`Cslib.Complexity.coNPHard`).

We formalize both:
1. Kuske's polynomial-time embedding `nfaToTPDS` of any NFA over a dependence alphabet `(Σ, D)`
   into a saturated tPDS over `Γ = Σ ∪ {⊤}` (`main.tex` lines 563–580), proving exact equivalence
   between loop-connectedness of `nfaToTPDS` and connectedness of all cycle alphabets in the NFA.
2. A self-contained polynomial-time reduction from `Cslib.Complexity.UNSAT` (coNP-complete via
   `Cslib.Complexity.CookLevin.UNSAT_coNPComplete`) to NFA cycle-connectedness (Muscholl–Petersen
   `[MusP99, Prop. 4]`), composed with `nfaToTPDS`, yielding `coNPHard` unconditionally under
   standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_15733

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Canonical Binary Encoding of `FinTPDS` and Saturated tPDSs -/

/-- Canonical polynomial-size binary encoding of `FinTPDS` matching `FinTPDS.toTupleEquiv`. -/
@[expose] def encFinTPDS : FinTPDS ↪ List Bool :=
  (⟨fun P : FinTPDS => ((P.numStates, P.numAlpha), (P.depEdges, P.trans)),
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl⟩ :
    FinTPDS ↪ (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ × List ℕ × ℕ))).trans
    (encPair
      (encPair encNat encNat)
      (encPair
        (encList (encPair encNat encNat))
        (encList
          (encPair encNat (encPair encNat (encPair (encList encNat) encNat))))))

/-- The subtype of saturated trace-pushdown systems (`main.tex` lines 557–559). -/
@[expose] def SaturatedTPDS : Type :=
  { P : FinTPDS // P.toPushdownSystem.IsTPDS ∧ P.toPushdownSystem.IsSaturated }

/-- Canonical encoding of `SaturatedTPDS` inherited from `encFinTPDS`. -/
@[expose] def encSaturatedTPDS : SaturatedTPDS ↪ List Bool :=
  ⟨fun P => encFinTPDS P.1, fun _ _ h => Subtype.ext (encFinTPDS.injective h)⟩

/-! ### Kuske's NFA-to-Saturated-tPDS Embedding (`main.tex` lines 563–580) -/

/-- Dependence edges on `Γ = Σ ∪ {⊤}` (with `⊤ = numSigma`), adding `(a, ⊤)` for every
`a < numSigma`. -/
@[expose] def nfaTopDepEdges (numSigma : ℕ) (depEdges : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  depEdges ++ (List.range numSigma).map fun a => (a, numSigma)

/-- Pushdown transitions `Δ = {(p, ⊤, [a, ⊤], q) | (p, a, q) ∈ nfaTrans}` (`main.tex` line 569). -/
@[expose] def nfaTopTrans (numSigma : ℕ) (nfaTrans : List (ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ × List ℕ × ℕ) :=
  nfaTrans.map fun t => (t.1, numSigma, [t.2.1, numSigma], t.2.2)

/-- Kuske's embedding of an NFA `(Fin numStates, Fin numSigma, nfaTrans)` over dependence edges
`depEdges` into a `FinTPDS` over `Γ = Fin (numSigma + 1)` with `⊤ = numSigma` (`main.tex` lines
565–570). -/
@[expose] def nfaToTPDS (numStates numSigma : ℕ) (depEdges : List (ℕ × ℕ))
    (nfaTrans : List (ℕ × ℕ × ℕ)) : FinTPDS where
  numStates := numStates
  numAlpha := numSigma + 1
  depEdges := nfaTopDepEdges numSigma depEdges
  trans := nfaTopTrans numSigma nfaTrans

/-- The top symbol `⊤ = numSigma` is dependent on every letter in `Γ = Fin (numSigma + 1)`. -/
theorem nfaToTPDS_dep_top (numStates numSigma : ℕ) (depEdges : List (ℕ × ℕ))
    (nfaTrans : List (ℕ × ℕ × ℕ)) (c : Fin (numSigma + 1)) :
    (nfaToTPDS numStates numSigma depEdges nfaTrans).toDependenceAlphabet.rel
      ⟨numSigma, Nat.lt_succ_self _⟩ c := by
  change (nfaToTPDS numStates numSigma depEdges nfaTrans).depBool numSigma c.val = true
  by_cases hc : c.val = numSigma
  · rw [hc]; exact FinTPDS.depBool_refl _ _
  · have hlt : c.val < numSigma := by omega
    rw [FinTPDS.depBool_eq_true_iff]
    simp only [nfaToTPDS, nfaTopDepEdges, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr (Or.inr (Or.inr ⟨c.val, hlt, rfl⟩))

/-- For letters in `Σ = Fin numSigma`, the dependence relation of `nfaToTPDS` agrees identically
with the underlying `depEdges`. -/
theorem nfaToTPDS_dep_castSucc (numStates numSigma : ℕ) (depEdges : List (ℕ × ℕ))
    (nfaTrans : List (ℕ × ℕ × ℕ)) (a b : Fin numSigma) :
    (nfaToTPDS numStates numSigma depEdges nfaTrans).toDependenceAlphabet.rel
      a.castSucc b.castSucc ↔
      (FinTPDS.mk numStates numSigma depEdges []).toDependenceAlphabet.rel a b := by
  change (nfaToTPDS numStates numSigma depEdges nfaTrans).depBool a.val b.val = true ↔
    (FinTPDS.mk numStates numSigma depEdges []).depBool a.val b.val = true
  rw [FinTPDS.depBool_eq_true_iff, FinTPDS.depBool_eq_true_iff]
  simp only [nfaToTPDS, nfaTopDepEdges, List.mem_append, List.mem_map, List.mem_range]
  have ha : numSigma ≠ a.val := Nat.ne_of_gt a.isLt
  have hb : numSigma ≠ b.val := Nat.ne_of_gt b.isLt
  simp [ha, hb]

/-- Every transition of `(nfaToTPDS ...).toPushdownSystem` has the form `(p, ⊤, [a, ⊤], q)` with
`(p.val, a.val, q.val) ∈ nfaTrans` and `a.val < numSigma`. -/
theorem mem_transitions_nfaToTPDS {numStates numSigma : ℕ} {depEdges : List (ℕ × ℕ)}
    {nfaTrans : List (ℕ × ℕ × ℕ)}
    {p q : Fin numStates} {a : Fin (numSigma + 1)} {w : List (Fin (numSigma + 1))} :
    (p, a, w, q) ∈ (nfaToTPDS numStates numSigma depEdges nfaTrans).toPushdownSystem.transitions ↔
      a = ⟨numSigma, Nat.lt_succ_self _⟩ ∧
        ∃ b : Fin (numSigma + 1), w = [b, ⟨numSigma, Nat.lt_succ_self _⟩] ∧
          (p.val, b.val, q.val) ∈ nfaTrans := by
  refine (FinTPDS.mem_transitions_toPushdownSystem
    (P := nfaToTPDS numStates numSigma depEdges nfaTrans) (p := p) (q := q) (a := a) (w := w)).trans
    ?_
  simp only [nfaToTPDS, nfaTopTrans, List.mem_map]
  constructor
  · rintro ⟨⟨p', b', q'⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hp, ha, hw, hq⟩
    have ha' : a = ⟨numSigma, Nat.lt_succ_self _⟩ := Fin.ext ha.symm
    cases w with
    | nil => simp at hw
    | cons x xs =>
      cases xs with
      | nil => simp at hw
      | cons y ys =>
        cases ys with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hw
          refine ⟨ha', x, ?_, ?_⟩
          · congr 1
            congr 1
            have hy : y.val = (⟨numSigma, Nat.lt_succ_self _⟩ : Fin (numSigma + 1)).val := hw.2.symm
            exact Fin.ext hy
          · rw [← hp, ← hw.1, ← hq]
            exact hmem
        | cons _ _ => simp at hw
  · rintro ⟨rfl, b, rfl, hmem⟩
    exact ⟨(p.val, b.val, q.val), hmem, by simp⟩

/-- `nfaToTPDS` is always a valid tPDS (`main.tex` line 571). -/
theorem isTPDS_nfaToTPDS (numStates numSigma : ℕ) (depEdges : List (ℕ × ℕ))
    (nfaTrans : List (ℕ × ℕ × ℕ)) :
    (nfaToTPDS numStates numSigma depEdges nfaTrans).toPushdownSystem.IsTPDS where
  dep_subset := by
    intro p a w q htr c _
    obtain ⟨rfl, _⟩ := mem_transitions_nfaToTPDS.mp htr
    exact (DependenceAlphabet.mem_depOf _).mpr (nfaToTPDS_dep_top _ _ _ _ c)
  commute := by
    intro p a v q b w r h1 h2 hind
    obtain ⟨rfl, _⟩ := mem_transitions_nfaToTPDS.mp h1
    obtain ⟨rfl, _⟩ := mem_transitions_nfaToTPDS.mp h2
    exact False.elim (hind.not_rel (DependenceAlphabet.refl _ _))

/-- `nfaToTPDS` is always saturated because no transition writes `ε` (`main.tex` lines 571–573). -/
theorem isSaturated_nfaToTPDS (numStates numSigma : ℕ) (depEdges : List (ℕ × ℕ))
    (nfaTrans : List (ℕ × ℕ × ℕ)) :
    (nfaToTPDS numStates numSigma depEdges nfaTrans).toPushdownSystem.IsSaturated := by
  rw [PushdownSystem.isSaturated_iff]
  intro p q r a b u v _ h2 _
  obtain ⟨_, _, hw, _⟩ := mem_transitions_nfaToTPDS.mp h2
  simp at hw

/-- Exact cycle-connectedness characterization of `nfaToTPDS` (`main.tex` lines 573–580):
when every transition `(p, b, q) ∈ nfaTrans` has `b < numSigma`, `nfaToTPDS` is loop-connected
iff every nonempty cycle in `nfaTrans` has connected alphabet in `(Fin numSigma, depEdges)`. -/
theorem isLoopConnected_nfaToTPDS_iff (numStates numSigma : ℕ) (depEdges : List (ℕ × ℕ))
    (nfaTrans : List (ℕ × ℕ × ℕ))
    (halpha : ∀ t ∈ nfaTrans, t.2.1 < numSigma) :
    (nfaToTPDS numStates numSigma depEdges nfaTrans).IsLoopConnectedTPDS ↔
      ∀ (n : ℕ) (p : Fin (n + 1) → Fin numStates) (b : Fin n → Fin numSigma),
        p 0 = p (Fin.last n) →
        (∀ i : Fin n, ((p i.castSucc).val, (b i).val, (p i.succ).val) ∈ nfaTrans) →
        (FinTPDS.mk numStates numSigma depEdges []).toDependenceAlphabet.IsConnected
          (DependenceAlphabet.wordAlph (List.ofFn b)) := by
  let P := nfaToTPDS numStates numSigma depEdges nfaTrans
  let D₀ := (FinTPDS.mk numStates numSigma depEdges []).toDependenceAlphabet
  have hconn_cast : ∀ (l : List (Fin numSigma)),
      P.toDependenceAlphabet.IsConnected (DependenceAlphabet.wordAlph (l.map Fin.castSucc)) ↔
        D₀.IsConnected (DependenceAlphabet.wordAlph l) := by
    intro l
    rw [DependenceAlphabet.isConnected_iff_reflTransGen,
      DependenceAlphabet.isConnected_iff_reflTransGen]
    constructor
    · intro h a ha b hb
      have ha' : a.castSucc ∈ DependenceAlphabet.wordAlph (l.map Fin.castSucc) := by
        rw [DependenceAlphabet.mem_wordAlph]
        exact List.mem_map.mpr ⟨a, DependenceAlphabet.mem_wordAlph.mp ha, rfl⟩
      have hb' : b.castSucc ∈ DependenceAlphabet.wordAlph (l.map Fin.castSucc) := by
        rw [DependenceAlphabet.mem_wordAlph]
        exact List.mem_map.mpr ⟨b, DependenceAlphabet.mem_wordAlph.mp hb, rfl⟩
      have hrt := h a.castSucc ha' b.castSucc hb'
      have hgen : ∀ x y : Fin (numSigma + 1),
          Relation.ReflTransGen
            (fun u v => u ∈ DependenceAlphabet.wordAlph (l.map Fin.castSucc) ∧
              v ∈ DependenceAlphabet.wordAlph (l.map Fin.castSucc) ∧
              P.toDependenceAlphabet.rel u v) x y →
          ∀ (hx : x.val < numSigma) (hy : y.val < numSigma),
            Relation.ReflTransGen
              (fun u v => u ∈ DependenceAlphabet.wordAlph l ∧
                v ∈ DependenceAlphabet.wordAlph l ∧ D₀.rel u v)
              ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
        intro x y hr
        induction hr with
        | refl => intro hx hy; exact Relation.ReflTransGen.refl
        | @tail u v _ hstep ih =>
          intro hx hv
          have hu_mem : u ∈ l.map Fin.castSucc := DependenceAlphabet.mem_wordAlph.mp hstep.1
          obtain ⟨u', hu'l, rfl⟩ := List.mem_map.mp hu_mem
          have hv_mem : v ∈ l.map Fin.castSucc := DependenceAlphabet.mem_wordAlph.mp hstep.2.1
          obtain ⟨v', hv'l, rfl⟩ := List.mem_map.mp hv_mem
          have hrel : D₀.rel u' v' :=
            (nfaToTPDS_dep_castSucc numStates numSigma depEdges nfaTrans u' v').mp hstep.2.2
          exact (ih hx u'.isLt).tail
            ⟨DependenceAlphabet.mem_wordAlph.mpr hu'l, DependenceAlphabet.mem_wordAlph.mpr hv'l,
              hrel⟩
      exact hgen a.castSucc b.castSucc hrt a.isLt b.isLt
    · intro h x hx y hy
      obtain ⟨a, hal, rfl⟩ := List.mem_map.mp (DependenceAlphabet.mem_wordAlph.mp hx)
      obtain ⟨b, hbl, rfl⟩ := List.mem_map.mp (DependenceAlphabet.mem_wordAlph.mp hy)
      have hrt := h a (DependenceAlphabet.mem_wordAlph.mpr hal)
        b (DependenceAlphabet.mem_wordAlph.mpr hbl)
      clear hx hy hal hbl
      induction hrt with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v _ hstep ih =>
        exact ih.tail
          ⟨DependenceAlphabet.mem_wordAlph.mpr
              (List.mem_map.mpr ⟨u, DependenceAlphabet.mem_wordAlph.mp hstep.1, rfl⟩),
            DependenceAlphabet.mem_wordAlph.mpr
              (List.mem_map.mpr ⟨v, DependenceAlphabet.mem_wordAlph.mp hstep.2.1, rfl⟩),
            (nfaToTPDS_dep_castSucc numStates numSigma depEdges nfaTrans u v).mpr hstep.2.2⟩
  have hflat_fn : ∀ (k : ℕ) (f : Fin k → Fin numSigma),
      (List.ofFn fun i : Fin k => [(f i).castSucc]).flatten = (List.ofFn f).map Fin.castSucc := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f
      simp only [List.ofFn_succ, List.flatten_cons, List.singleton_append, List.map_cons]
      congr 1
      exact ih (fun i => f i.succ)
  rw [FinTPDS.isLoopConnectedTPDS_iff, PushdownSystem.isLoopConnected_iff]
  constructor
  · rintro ⟨_, _, hloop⟩ n p b hp hstep
    let top : Fin (numSigma + 1) := ⟨numSigma, Nat.lt_succ_self _⟩
    have hc := hloop n p (fun _ => top) (fun i => [(b i).castSucc]) (fun _ => []) hp rfl (by
      intro i
      refine ⟨mem_transitions_nfaToTPDS.mpr ⟨rfl, (b i).castSucc, rfl, hstep i⟩, ?_⟩
      intro c hc; simp at hc)
    change P.toDependenceAlphabet.IsConnected
      (DependenceAlphabet.wordAlph (List.ofFn fun i : Fin n => [(b i).castSucc]).flatten) at hc
    rw [hflat_fn n b] at hc
    exact (hconn_cast (List.ofFn b)).mp hc
  · intro hcyc
    refine ⟨isTPDS_nfaToTPDS _ _ _ _, isSaturated_nfaToTPDS _ _ _ _, ?_⟩
    intro n p a u v hp ha hsteps
    cases n with
    | zero =>
      simp only [List.ofFn_zero, List.flatten_nil]
      have hemp : DependenceAlphabet.wordAlph ([] : List (Fin P.numAlpha)) = ∅ := by
        ext x; simp [DependenceAlphabet.mem_wordAlph]
      change P.toDependenceAlphabet.IsConnected (DependenceAlphabet.wordAlph [])
      rw [hemp]
      exact DependenceAlphabet.isConnected_empty _
    | succ m =>
      have hdecomp : ∀ i : Fin (m + 1),
          ∃ b : Fin numSigma, u i = [b.castSucc] ∧
            ((p i.castSucc).val, b.val, (p i.succ).val) ∈ nfaTrans := by
        intro i
        obtain ⟨htr, hind⟩ := hsteps i
        obtain ⟨_, b', hw, hmem⟩ := mem_transitions_nfaToTPDS.mp htr
        have hb'_lt : b'.val < numSigma := halpha _ hmem
        have hlen : (u i ++ a i.succ :: v i).length = 2 := by rw [hw]; rfl
        have hv_nil : v i = [] := by
          cases hvi : v i with
          | nil => rfl
          | cons c cs =>
            rw [hvi] at hw hlen
            cases hui : u i with
            | nil =>
              rw [hui] at hw hlen
              cases cs with
              | nil =>
                simp only [List.nil_append] at hw
                injection hw with h1 h2
                injection h2 with hc _
                have hc_mem : c ∈ v i := by rw [hvi]; exact List.mem_cons_self
                have hrel := nfaToTPDS_dep_top numStates numSigma depEdges nfaTrans (a i.succ)
                exact False.elim ((hind c hc_mem).not_rel
                  (hc ▸ DependenceAlphabet.symm _ hrel))
              | cons _ _ =>
                simp only [List.nil_append, List.length_cons] at hlen
                omega
            | cons d ds =>
              rw [hui] at hlen
              simp only [List.length_append, List.length_cons] at hlen
              omega
        rw [hv_nil] at hw hlen
        cases hui : u i with
        | nil =>
          rw [hui] at hlen
          simp only [List.nil_append, List.length_cons, List.length_nil] at hlen
          omega
        | cons d ds =>
          rw [hui] at hw hlen
          cases ds with
          | nil =>
            simp only [List.cons_append, List.nil_append] at hw
            injection hw with hd _
            refine ⟨⟨b'.val, hb'_lt⟩, ?_, hmem⟩
            have hd' : d = (⟨b'.val, hb'_lt⟩ : Fin numSigma).castSucc := by
              rw [hd]; exact Fin.ext rfl
            exact congrArg (· :: []) hd'
          | cons _ _ =>
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            omega
      choose b hb_u hb_tr using hdecomp
      have hflat : (List.ofFn u).flatten = (List.ofFn b).map Fin.castSucc := by
        have h1 : List.ofFn u = List.ofFn (fun i => [(b i).castSucc]) := by
          congr 1; funext i; exact hb_u i
        rw [h1]
        exact hflat_fn (m + 1) b
      change P.toDependenceAlphabet.IsConnected (DependenceAlphabet.wordAlph (List.ofFn u).flatten)
      rw [hflat]
      exact (hconn_cast (List.ofFn b)).mpr (hcyc (m + 1) p b hp hb_tr)

/-! ### Muscholl–Petersen Reduction from `UNSAT` (`[MusP99, Prop. 4]`) -/

/-- Dependence edges on `Σ = {L=0, R=1} ∪ {pos(i)=2+2i, neg(i)=2+2i+1 | i < k}`:
`L` connects to every `pos(i)`, `R` connects to every `neg(i)`, and `pos(i)` connects to `neg(i)`
for each `i < k`. -/
@[expose] def unsatDepEdges (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun i =>
    [(0, 2 + 2 * i), (1, 2 + 2 * i + 1), (2 + 2 * i, 2 + 2 * i + 1)]

/-- NFA transitions on `m + 2` states (`0 → 1 → ⋯ → m + 1 → 0`) for a CNF formula `φ` with
`m = φ.length` clauses and `V = φ.distinctVars`. -/
@[expose] def unsatNFATrans (φ : CNF ℕ) : List (ℕ × ℕ × ℕ) :=
  let V := φ.distinctVars
  (0, 0, 1) :: (φ.length + 1, 1, 0) ::
    φ.zipIdx.flatMap fun cj =>
      cj.1.map fun lit =>
        let idx := V.idxOf lit.1
        (cj.2 + 1, if lit.2 then 2 + 2 * idx else 2 + 2 * idx + 1, cj.2 + 2)

/-- Complete reduction from `CNF ℕ` to `FinTPDS` composing `unsatNFATrans` with `nfaToTPDS`. -/
@[expose] def unsatToTPDS (φ : CNF ℕ) : FinTPDS :=
  nfaToTPDS (φ.length + 2) (2 * φ.distinctVars.length + 2)
    (unsatDepEdges φ.distinctVars.length) (unsatNFATrans φ)

private theorem unsatNFATrans_alpha_lt (φ : CNF ℕ) :
    ∀ t ∈ unsatNFATrans φ, t.2.1 < 2 * φ.distinctVars.length + 2 := by
  intro t ht
  simp only [unsatNFATrans, List.mem_cons, List.mem_flatMap, List.mem_map] at ht
  rcases ht with rfl | rfl | ⟨⟨c, j⟩, hcj, lit, hlit, rfl⟩
  · simp
  · simp
  · have hc_mem : c ∈ φ := by
      have hinfo := List.mem_zipIdx hcj
      have hj : j < φ.length := by omega
      have hget : φ[j]? = some c := by
        simpa using (List.getElem?_eq_getElem hj).trans (congrArg some hinfo.2.2.symm)
      exact List.mem_of_getElem? hget
    have hv_mem : lit.1 ∈ φ.distinctVars := by
      rw [CNF.mem_distinctVars]
      exact CNF.mem_vars.mpr ⟨c, hc_mem, lit.2, hlit⟩
    have hidx : φ.distinctVars.idxOf lit.1 < φ.distinctVars.length :=
      List.idxOf_lt_length_of_mem hv_mem
    cases lit.2 <;> simp <;> omega

private theorem unsatDep_rel_iff (k : ℕ) (a b : Fin (2 * k + 2)) :
    (FinTPDS.mk 0 (2 * k + 2) (unsatDepEdges k) []).toDependenceAlphabet.rel a b ↔
      a = b ∨
      (a.val = 0 ∧ ∃ i < k, b.val = 2 + 2 * i) ∨
      (b.val = 0 ∧ ∃ i < k, a.val = 2 + 2 * i) ∨
      (a.val = 1 ∧ ∃ i < k, b.val = 2 + 2 * i + 1) ∨
      (b.val = 1 ∧ ∃ i < k, a.val = 2 + 2 * i + 1) ∨
      (∃ i < k, (a.val = 2 + 2 * i ∧ b.val = 2 + 2 * i + 1) ∨
        (b.val = 2 + 2 * i ∧ a.val = 2 + 2 * i + 1)) := by
  change (FinTPDS.mk 0 (2 * k + 2) (unsatDepEdges k) []).depBool a.val b.val = true ↔ _
  rw [FinTPDS.depBool_eq_true_iff]
  simp only [unsatDepEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro (h | ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, i, hi, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, i, hi, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, Or.inl ⟨h1, h2⟩⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, i, hi, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, i, hi, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, Or.inr ⟨h1, h2⟩⟩))))
  · rintro (h | ⟨ha, i, hi, hb⟩ | ⟨hb, i, hi, ha⟩ | ⟨ha, i, hi, hb⟩ | ⟨hb, i, hi, ha⟩ |
      ⟨i, hi, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, hi, Or.inl ⟨ha, hb⟩⟩)
    · exact Or.inr (Or.inr ⟨i, hi, Or.inl ⟨hb, ha⟩⟩)
    · exact Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inl ⟨ha, hb⟩)⟩)
    · exact Or.inr (Or.inr ⟨i, hi, Or.inr (Or.inl ⟨hb, ha⟩)⟩)
    · exact Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr ⟨ha, hb⟩)⟩)
    · exact Or.inr (Or.inr ⟨i, hi, Or.inr (Or.inr ⟨hb, ha⟩)⟩)

/-- Core graph-connectivity characterization of `unsatDepEdges k`: any subset `S` containing both
`L = 0` and `R = 1` is connected iff `S` contains a complementary pair `{pos(i), neg(i)}`. -/
private theorem unsatDep_isConnected_iff (k : ℕ) (S : Set (Fin (2 * k + 2)))
    (hL : ⟨0, by omega⟩ ∈ S) (hR : ⟨1, by omega⟩ ∈ S) :
    (FinTPDS.mk 0 (2 * k + 2) (unsatDepEdges k) []).toDependenceAlphabet.IsConnected S ↔
      ∃ i : ℕ, ∃ hi : i < k,
        ⟨2 + 2 * i, by omega⟩ ∈ S ∧ ⟨2 + 2 * i + 1, by omega⟩ ∈ S := by
  let D := (FinTPDS.mk 0 (2 * k + 2) (unsatDepEdges k) []).toDependenceAlphabet
  let step : Fin (2 * k + 2) → Fin (2 * k + 2) → Prop :=
    fun x y => x ∈ S ∧ y ∈ S ∧ D.rel x y
  rw [DependenceAlphabet.isConnected_iff_reflTransGen]
  constructor
  · intro hconn
    by_contra hno
    push Not at hno
    have hpres : ∀ x y : Fin (2 * k + 2), Relation.ReflTransGen step x y →
        x.val % 2 = 0 → y.val % 2 = 0 := by
      intro x y hrt
      induction hrt with
      | refl => exact id
      | @tail u v _ hstep ih =>
        intro hx
        have hu : u.val % 2 = 0 := ih hx
        have hrel := (unsatDep_rel_iff k u v).mp hstep.2.2
        rcases hrel with rfl | ⟨_, i, hi, hv⟩ | ⟨hv, _, _, _⟩ | ⟨hu1, _, _, _⟩ |
            ⟨_, _, _, hu1⟩ | ⟨i, hi, ⟨hu2, hv2⟩ | ⟨hv2, hu2⟩⟩
        · exact hu
        · omega
        · omega
        · omega
        · omega
        · have hu' : u = ⟨2 + 2 * i, by omega⟩ := Fin.ext hu2
          have hv' : v = ⟨2 + 2 * i + 1, by omega⟩ := Fin.ext hv2
          exact False.elim (hno i hi (hu' ▸ hstep.1) (hv' ▸ hstep.2.1))
        · omega
    have h1 := hpres ⟨0, by omega⟩ ⟨1, by omega⟩ (hconn _ hL _ hR) rfl
    simp at h1
  · rintro ⟨i, hi, hpos, hneg⟩ a ha b hb
    have hto0 : ∀ x ∈ S, x.val % 2 = 0 → Relation.ReflTransGen step x ⟨0, by omega⟩ := by
      intro x hx hxe
      by_cases hx0 : x.val = 0
      · have hx' : x = ⟨0, by omega⟩ := Fin.ext hx0
        exact hx' ▸ Relation.ReflTransGen.refl
      · have hlt : x.val < 2 * k + 2 := x.isLt
        have hj : (x.val - 2) / 2 < k := by omega
        have hxj : x.val = 2 + 2 * ((x.val - 2) / 2) := by omega
        exact Relation.ReflTransGen.single ⟨hx, hL,
          (unsatDep_rel_iff k x ⟨0, by omega⟩).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, _, hj, hxj⟩)))⟩
    have h0to : ∀ x ∈ S, x.val % 2 = 0 → Relation.ReflTransGen step ⟨0, by omega⟩ x := by
      intro x hx hxe
      by_cases hx0 : x.val = 0
      · have hx' : x = ⟨0, by omega⟩ := Fin.ext hx0
        exact hx' ▸ Relation.ReflTransGen.refl
      · have hlt : x.val < 2 * k + 2 := x.isLt
        have hj : (x.val - 2) / 2 < k := by omega
        have hxj : x.val = 2 + 2 * ((x.val - 2) / 2) := by omega
        exact Relation.ReflTransGen.single ⟨hL, hx,
          (unsatDep_rel_iff k ⟨0, by omega⟩ x).mpr (Or.inr (Or.inl ⟨rfl, _, hj, hxj⟩))⟩
    have hto1 : ∀ x ∈ S, x.val % 2 = 1 → Relation.ReflTransGen step x ⟨1, by omega⟩ := by
      intro x hx hxo
      by_cases hx1 : x.val = 1
      · have hx' : x = ⟨1, by omega⟩ := Fin.ext hx1
        exact hx' ▸ Relation.ReflTransGen.refl
      · have hlt : x.val < 2 * k + 2 := x.isLt
        have hj : (x.val - 2) / 2 < k := by omega
        have hxj : x.val = 2 + 2 * ((x.val - 2) / 2) + 1 := by omega
        exact Relation.ReflTransGen.single ⟨hx, hR,
          (unsatDep_rel_iff k x ⟨1, by omega⟩).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, hj, hxj⟩)))))⟩
    have h1to : ∀ x ∈ S, x.val % 2 = 1 → Relation.ReflTransGen step ⟨1, by omega⟩ x := by
      intro x hx hxo
      by_cases hx1 : x.val = 1
      · have hx' : x = ⟨1, by omega⟩ := Fin.ext hx1
        exact hx' ▸ Relation.ReflTransGen.refl
      · have hlt : x.val < 2 * k + 2 := x.isLt
        have hj : (x.val - 2) / 2 < k := by omega
        have hxj : x.val = 2 + 2 * ((x.val - 2) / 2) + 1 := by omega
        exact Relation.ReflTransGen.single ⟨hR, hx,
          (unsatDep_rel_iff k ⟨1, by omega⟩ x).mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, hj, hxj⟩))))⟩
    have h01 : Relation.ReflTransGen step ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      have s1 : step ⟨0, by omega⟩ ⟨2 + 2 * i, by omega⟩ :=
        ⟨hL, hpos, (unsatDep_rel_iff k _ _).mpr (Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩))⟩
      have s2 : step ⟨2 + 2 * i, by omega⟩ ⟨2 + 2 * i + 1, by omega⟩ :=
        ⟨hpos, hneg,
          (unsatDep_rel_iff k _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩)))))⟩
      have s3 : step ⟨2 + 2 * i + 1, by omega⟩ ⟨1, by omega⟩ :=
        ⟨hneg, hR,
          (unsatDep_rel_iff k _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨rfl, i, hi, rfl⟩)))))⟩
      exact (Relation.ReflTransGen.single s1).trans
        ((Relation.ReflTransGen.single s2).trans (Relation.ReflTransGen.single s3))
    have h10 : Relation.ReflTransGen step ⟨1, by omega⟩ ⟨0, by omega⟩ := by
      have s1 : step ⟨1, by omega⟩ ⟨2 + 2 * i + 1, by omega⟩ :=
        ⟨hR, hneg,
          (unsatDep_rel_iff k _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩))))⟩
      have s2 : step ⟨2 + 2 * i + 1, by omega⟩ ⟨2 + 2 * i, by omega⟩ :=
        ⟨hneg, hpos,
          (unsatDep_rel_iff k _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩)))))⟩
      have s3 : step ⟨2 + 2 * i, by omega⟩ ⟨0, by omega⟩ :=
        ⟨hpos, hL,
          (unsatDep_rel_iff k _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)))⟩
      exact (Relation.ReflTransGen.single s1).trans
        ((Relation.ReflTransGen.single s2).trans (Relation.ReflTransGen.single s3))
    rcases Nat.mod_two_eq_zero_or_one a.val with ha0 | ha1 <;>
      rcases Nat.mod_two_eq_zero_or_one b.val with hb0 | hb1
    · exact (hto0 a ha ha0).trans (h0to b hb hb0)
    · exact (hto0 a ha ha0).trans (h01.trans (h1to b hb hb1))
    · exact (hto1 a ha ha1).trans (h10.trans (h0to b hb hb0))
    · exact (hto1 a ha ha1).trans (h1to b hb hb1)

/-- Correctness of the reduction `unsatToTPDS`: `φ ∈ UNSAT` iff `unsatToTPDS φ` is
loop-connected (`main.tex` lines 554–583). -/
theorem unsat_iff_isLoopConnected_unsatToTPDS (φ : CNF ℕ) :
    φ ∈ UNSAT ↔ (unsatToTPDS φ).IsLoopConnectedTPDS := by
  rw [mem_UNSAT, unsatToTPDS,
    isLoopConnected_nfaToTPDS_iff _ _ _ _ (unsatNFATrans_alpha_lt φ)]
  let V := φ.distinctVars
  let k := V.length
  let m := φ.length
  constructor
  · intro hunsat n p b hp hstep
    cases n with
    | zero =>
      simp only [List.ofFn_zero]
      have hemp : DependenceAlphabet.wordAlph
          ([] : List (Fin (2 * φ.distinctVars.length + 2))) = ∅ := by
        ext x; simp [DependenceAlphabet.mem_wordAlph]
      rw [hemp]
      exact DependenceAlphabet.isConnected_empty _
    | succ r =>
      have hmod_step : ∀ i : Fin (r + 1),
          (p i.succ).val = ((p i.castSucc).val + 1) % (m + 2) := by
        intro i
        have hi := hstep i
        simp only [unsatNFATrans, List.mem_cons, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
          at hi
        rcases hi with ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ | ⟨⟨c, j⟩, hcj, _, _, h1, _, h2⟩
        · rw [h1, h2]; exact (Nat.mod_eq_of_lt (by omega)).symm
        · rw [h1, h2]; simp [m]
        · have hinfo := List.mem_zipIdx hcj
          have hj : j < m := by omega
          simp only at h1 h2
          rw [← h1, ← h2]
          exact (Nat.mod_eq_of_lt (by omega)).symm
      have hmod_walk : ∀ t : Fin (r + 2), (p t).val = ((p 0).val + t.val) % (m + 2) := by
        intro ⟨t, ht⟩
        induction t with
        | zero =>
          simp only [add_zero]
          exact (Nat.mod_eq_of_lt (p 0).isLt).symm
        | succ t ih =>
          have ht' : t < r + 1 := by omega
          have h1 := hmod_step ⟨t, ht'⟩
          have h2 := ih (by omega)
          change (p (⟨t, ht'⟩ : Fin (r + 1)).succ).val = _
          rw [h1]
          change ((p ⟨t, by omega⟩).val + 1) % (m + 2) = _
          rw [h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hdiv : (m + 2) ∣ (r + 1) := by
        have hlast := hmod_walk (Fin.last (r + 1))
        rw [← hp] at hlast
        have hlt := (p 0).isLt
        have h1 : (p 0).val % (m + 2) = ((p 0).val + (r + 1)) % (m + 2) := by
          rw [Nat.mod_eq_of_lt hlt]; exact hlast
        have h2 : ((p 0).val + (r + 1)) % (m + 2) = ((p 0).val + (r + 1) % (m + 2)) % (m + 2) := by
          rw [Nat.add_mod (p 0).val (r + 1), Nat.add_mod (p 0).val ((r + 1) % (m + 2)), Nat.mod_mod]
        have hrem : (r + 1) % (m + 2) = 0 := by
          have h3 : (r + 1) % (m + 2) < m + 2 := Nat.mod_lt _ (by omega)
          by_contra hne
          by_cases hsum : (p 0).val + (r + 1) % (m + 2) < m + 2
          · rw [h2, Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt hlt] at h1
            omega
          · have hsub : ((p 0).val + (r + 1) % (m + 2)) % (m + 2) =
                (p 0).val + (r + 1) % (m + 2) - (m + 2) := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [h2, hsub, Nat.mod_eq_of_lt hlt] at h1
            omega
        exact Nat.dvd_of_mod_eq_zero hrem
      have hge : m + 2 ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) hdiv
      have hhit : ∀ s : ℕ, s < m + 2 → ∃ i : Fin (r + 1), (p i.castSucc).val = s := by
        intro s hs
        let d := (s + (m + 2) - (p 0).val) % (m + 2)
        have hd : d < m + 2 := Nat.mod_lt _ (by omega)
        refine ⟨⟨d, by omega⟩, ?_⟩
        have hw := hmod_walk ⟨d, by omega⟩
        change (p ⟨d, by omega⟩).val = s
        rw [hw]
        have hlt0 := (p 0).isLt
        have hcalc : ((p 0).val + d) % (m + 2) = s % (m + 2) := by
          dsimp only [d]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsum : (p 0).val + (s + (m + 2) - (p 0).val) = s + (m + 2) := by omega
          rw [hsum, Nat.add_mod_right]
        rw [hcalc, Nat.mod_eq_of_lt hs]
      let S : Set (Fin (2 * k + 2)) := DependenceAlphabet.wordAlph (List.ofFn b)
      have hL : ⟨0, by omega⟩ ∈ S := by
        obtain ⟨i, hi⟩ := hhit 0 (by omega)
        have htr := hstep i
        simp only [unsatNFATrans, List.mem_cons, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
          hi] at htr
        rcases htr with ⟨_, hb0, _⟩ | ⟨h0, _, _⟩ | ⟨⟨c, j⟩, _, _, _, h0, _, _⟩
        · have hb' : b i = ⟨0, by omega⟩ := Fin.ext hb0
          rw [← hb']
          exact DependenceAlphabet.mem_wordAlph.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
        · omega
        · omega
      have hR : ⟨1, by omega⟩ ∈ S := by
        obtain ⟨i, hi⟩ := hhit (m + 1) (by omega)
        have htr := hstep i
        simp only [unsatNFATrans, List.mem_cons, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
          hi] at htr
        rcases htr with ⟨h0, _, _⟩ | ⟨_, hb1, _⟩ | ⟨⟨c, j⟩, hcj, _, _, h0, _, _⟩
        · omega
        · have hb' : b i = ⟨1, by omega⟩ := Fin.ext hb1
          rw [← hb']
          exact DependenceAlphabet.mem_wordAlph.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
        · have hinfo := List.mem_zipIdx hcj
          omega
      change (FinTPDS.mk 0 (2 * k + 2) (unsatDepEdges k) []).toDependenceAlphabet.IsConnected S
      rw [unsatDep_isConnected_iff k S hL hR]
      by_contra hno
      push Not at hno
      apply hunsat
      classical
      let σ : ℕ → Bool := fun v =>
        if h : V.idxOf v < k then decide (⟨2 + 2 * V.idxOf v, by omega⟩ ∈ S) else false
      refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun c hc => ?_⟩
      obtain ⟨j, hj, hcj_eq⟩ := List.getElem_of_mem hc
      obtain ⟨i, hi⟩ := hhit (j + 1) (by omega)
      have htr := hstep i
      simp only [unsatNFATrans, List.mem_cons, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
        hi] at htr
      rcases htr with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨⟨c', j'⟩, hcj', lit, hlit, hj_eq, hb_eq, _⟩
      · omega
      · omega
      · have hj' : j = j' := by omega
        subst hj'
        have hinfo := List.mem_zipIdx hcj'
        have hc_eq : c = c' := by
          have := hinfo.2.2
          simpa [hcj_eq] using this.symm
        subst hc_eq
        have hk_eq : k = φ.distinctVars.length := rfl
        have hv_mem : lit.1 ∈ V :=
          CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c, hc, lit.2, hlit⟩)
        have hidx : V.idxOf lit.1 < k := List.idxOf_lt_length_of_mem hv_mem
        have hb_mem : b i ∈ S := DependenceAlphabet.mem_wordAlph.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
        rw [Clause.eval_eq_true_iff]
        refine ⟨lit, hlit, ?_⟩
        cases hpol : lit.2 with
        | true =>
          simp only [hpol, ↓reduceIte] at hb_eq
          have hpos_mem : ⟨2 + 2 * V.idxOf lit.1, by omega⟩ ∈ S := by
            have heq : b i = ⟨2 + 2 * V.idxOf lit.1, by omega⟩ := Fin.ext hb_eq.symm
            exact heq ▸ hb_mem
          simp [σ, hidx, hpos_mem]
        | false =>
          simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hb_eq
          have hneg_mem : ⟨2 + 2 * V.idxOf lit.1 + 1, by omega⟩ ∈ S := by
            have heq : b i = ⟨2 + 2 * V.idxOf lit.1 + 1, by omega⟩ := Fin.ext hb_eq.symm
            exact heq ▸ hb_mem
          have hnot_pos : ⟨2 + 2 * V.idxOf lit.1, by omega⟩ ∉ S := fun hpos =>
            hno (V.idxOf lit.1) hidx hpos hneg_mem
          simp [σ, hidx, hnot_pos]
  · intro hloop ⟨σ, hσ⟩
    have hsat_cl : ∀ j : Fin m, ∃ lit ∈ φ[j.val]'j.isLt, σ lit.1 = lit.2 := by
      intro j
      exact (Clause.eval_eq_true_iff σ _).mp
        ((CNF.eval_eq_true_iff σ φ).mp hσ _ (List.getElem_mem j.isLt))
    choose lit hlit_mem hlit_val using hsat_cl
    let p : Fin (m + 3) → Fin (m + 2) := fun i =>
      if h : i.val < m + 2 then ⟨i.val, h⟩ else ⟨0, by omega⟩
    let b : Fin (m + 2) → Fin (2 * k + 2) := fun i =>
      if h0 : i.val = 0 then ⟨0, by omega⟩
      else if hm : i.val = m + 1 then ⟨1, by omega⟩
      else
        let j : Fin m := ⟨i.val - 1, by omega⟩
        let v := (lit j).1
        have hv : v ∈ V :=
          CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
            ⟨φ[j.val]'j.isLt, List.getElem_mem j.isLt, (lit j).2, hlit_mem j⟩)
        have hidx : V.idxOf v < k := List.idxOf_lt_length_of_mem hv
        if (lit j).2 then ⟨2 + 2 * V.idxOf v, by omega⟩ else ⟨2 + 2 * V.idxOf v + 1, by omega⟩
    have hp0 : p 0 = p (Fin.last (m + 2)) := by
      simp [p]
    have hsteps : ∀ i : Fin (m + 2),
        ((p i.castSucc).val, (b i).val, (p i.succ).val) ∈ unsatNFATrans φ := by
      intro i
      by_cases h0 : i.val = 0
      · simp only [p, b, h0, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ, unsatNFATrans,
          List.mem_cons]
        have h1lt : 1 < m + 2 := by omega
        simp [h1lt]
      · by_cases hm : i.val = m + 1
        · simp only [p, b, hm, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ, unsatNFATrans,
            List.mem_cons]
          have h1 : m + 1 < m + 2 := by omega
          simp [h1, m]
        · have hjlt : i.val - 1 < m := by omega
          let j : Fin m := ⟨i.val - 1, hjlt⟩
          have hlt1 : i.val < m + 2 := i.isLt
          have hlt2 : i.val + 1 < m + 2 := by omega
          have hzip : (φ[j.val]'j.isLt, j.val) ∈ φ.zipIdx := by
            rw [List.mem_zipIdx_iff_getElem?]
            simp [List.getElem?_eq_getElem j.isLt]
          simp only [p, b, h0, hm, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ, hlt1, hlt2,
            unsatNFATrans, List.mem_cons, List.mem_flatMap, List.mem_map]
          refine Or.inr (Or.inr ⟨(φ[j.val]'j.isLt, j.val), hzip, lit j, hlit_mem j, ?_⟩)
          have h1 : j.val + 1 = i.val := by simp [j]; omega
          have h2 : j.val + 2 = i.val + 1 := by simp [j]; omega
          change (j.val + 1, if (lit j).2 = true then 2 + 2 * V.idxOf (lit j).1
              else 2 + 2 * V.idxOf (lit j).1 + 1, j.val + 2) =
            (i.val, (if (lit j).2 = true then (⟨2 + 2 * V.idxOf (lit j).1, _⟩ : Fin (2 * k + 2))
              else ⟨2 + 2 * V.idxOf (lit j).1 + 1, _⟩).val, i.val + 1)
          rw [h1, h2]
          by_cases hpol : (lit j).2 = true <;> simp [hpol]
    have hconn := hloop (m + 2) p b hp0 hsteps
    have hL : ⟨0, by omega⟩ ∈ DependenceAlphabet.wordAlph (List.ofFn b) := by
      have : b ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [b]
      rw [← this]
      exact DependenceAlphabet.mem_wordAlph.mpr (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩)
    have hR : ⟨1, by omega⟩ ∈ DependenceAlphabet.wordAlph (List.ofFn b) := by
      have : b ⟨m + 1, by omega⟩ = ⟨1, by omega⟩ := by simp [b]
      rw [← this]
      exact DependenceAlphabet.mem_wordAlph.mpr (List.mem_ofFn.mpr ⟨⟨m + 1, by omega⟩, rfl⟩)
    obtain ⟨idx, hidx, hpos, hneg⟩ := (unsatDep_isConnected_iff k _ hL hR).mp hconn
    obtain ⟨i₁, hi₁⟩ := List.mem_ofFn.mp (DependenceAlphabet.mem_wordAlph.mp hpos)
    obtain ⟨i₂, hi₂⟩ := List.mem_ofFn.mp (DependenceAlphabet.mem_wordAlph.mp hneg)
    have hval₁ : (b i₁).val = 2 + 2 * idx := by simpa using congrArg Fin.val hi₁
    have hval₂ : (b i₂).val = 2 + 2 * idx + 1 := by simpa using congrArg Fin.val hi₂
    have hi₁_0 : i₁.val ≠ 0 := by
      intro h; simp only [b, h, ↓reduceDIte] at hval₁; omega
    have hi₁_m : i₁.val ≠ m + 1 := by
      intro h; have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [b, h, hne, ↓reduceDIte] at hval₁; omega
    have hi₂_0 : i₂.val ≠ 0 := by
      intro h; simp only [b, h, ↓reduceDIte] at hval₂; omega
    have hi₂_m : i₂.val ≠ m + 1 := by
      intro h; have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [b, h, hne, ↓reduceDIte] at hval₂; omega
    let j₁ : Fin m := ⟨i₁.val - 1, by omega⟩
    let j₂ : Fin m := ⟨i₂.val - 1, by omega⟩
    simp only [b, hi₁_0, hi₁_m, ↓reduceDIte] at hval₁
    simp only [b, hi₂_0, hi₂_m, ↓reduceDIte] at hval₂
    have hpol₁ : (lit j₁).2 = true := by
      cases h : (lit j₁).2
      · simp [h, j₁] at hval₁; omega
      · rfl
    have hpol₂ : (lit j₂).2 = false := by
      cases h : (lit j₂).2
      · rfl
      · simp [h, j₂] at hval₂; omega
    have hpol₁' : (lit ⟨i₁.val - 1, by omega⟩).2 = true := hpol₁
    have hpol₂' : (lit ⟨i₂.val - 1, by omega⟩).2 = false := hpol₂
    simp only [hpol₁', ↓reduceIte] at hval₁
    simp only [hpol₂', Bool.false_eq_true, ↓reduceIte] at hval₂
    have hidx₁ : V.idxOf (lit j₁).1 = idx := by
      change 2 + 2 * V.idxOf (lit j₁).1 = 2 + 2 * idx at hval₁
      omega
    have hidx₂ : V.idxOf (lit j₂).1 = idx := by
      change 2 + 2 * V.idxOf (lit j₂).1 + 1 = 2 + 2 * idx + 1 at hval₂
      omega
    have hv₁_mem : (lit j₁).1 ∈ V :=
      CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
        ⟨φ[j₁.val]'j₁.isLt, List.getElem_mem j₁.isLt, (lit j₁).2, hlit_mem j₁⟩)
    have hv₂_mem : (lit j₂).1 ∈ V :=
      CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
        ⟨φ[j₂.val]'j₂.isLt, List.getElem_mem j₂.isLt, (lit j₂).2, hlit_mem j₂⟩)
    have hv_eq : (lit j₁).1 = (lit j₂).1 := by
      have h1 : V[idx]'hidx = (lit j₁).1 := by
        simpa [hidx₁] using List.getElem_idxOf (xs := V) (x := (lit j₁).1) (by omega)
      have h2 : V[idx]'hidx = (lit j₂).1 := by
        simpa [hidx₂] using List.getElem_idxOf (xs := V) (x := (lit j₂).1) (by omega)
      exact h1.symm.trans h2
    have htrue : σ (lit j₁).1 = true := by rw [hlit_val j₁, hpol₁]
    have hfalse : σ (lit j₂).1 = false := by rw [hlit_val j₂, hpol₂]
    rw [hv_eq, hfalse] at htrue
    exact Bool.false_ne_true htrue

/-! ### Polynomial-Time Computability and `coNPHard` Theorem (`main.tex` lines 554–583) -/

private theorem poly_unary_to_binary {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) : ComputableInPolyTime f enc encNat :=
  ComputableInPolyTime.comp' (f := fun n => n) (g := f) ComputableInPolyTime.unary_to_binary hf

private theorem poly_unsatDepEdges :
    ComputableInPolyTime (fun φ : CNF ℕ => unsatDepEdges φ.distinctVars.length)
      encCNF (encList (encPair encNat encNat)) := by
  have hV : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hk : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length) encCNF encUnary :=
    ComputableInPolyTime.comp' (ComputableInPolyTime.length_list encNat) hV
  have hrange : ComputableInPolyTime (fun φ : CNF ℕ => List.range φ.distinctVars.length)
      encCNF (encList encUnary) :=
    ComputableInPolyTime.comp' ComputableInPolyTime.range hk
  have hbody : ComputableInPolyTime
      (fun p : Unit × ℕ =>
        [(0, 2 + 2 * p.2), (1, 2 + 2 * p.2 + 1), (2 + 2 * p.2, 2 + 2 * p.2 + 1)])
      (encPair encUnit encUnary) (encList (encPair encNat encNat)) := by
    have hi : ComputableInPolyTime (fun p : Unit × ℕ => p.2)
        (encPair encUnit encUnary) encUnary := ComputableInPolyTime.snd encUnit encUnary
    have hpos_u : ComputableInPolyTime (fun p : Unit × ℕ => 2 + 2 * p.2)
        (encPair encUnit encUnary) encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hi)
    have hneg_u : ComputableInPolyTime (fun p : Unit × ℕ => 2 + 2 * p.2 + 1)
        (encPair encUnit encUnary) encUnary :=
      ComputableInPolyTime.unary_add' hpos_u (ComputableInPolyTime.const 1)
    have hpos : ComputableInPolyTime (fun p : Unit × ℕ => 2 + 2 * p.2)
        (encPair encUnit encUnary) encNat := poly_unary_to_binary hpos_u
    have hneg : ComputableInPolyTime (fun p : Unit × ℕ => 2 + 2 * p.2 + 1)
        (encPair encUnit encUnary) encNat := poly_unary_to_binary hneg_u
    have h0 : ComputableInPolyTime (fun _ : Unit × ℕ => (0 : ℕ))
        (encPair encUnit encUnary) encNat := ComputableInPolyTime.const 0
    have h1 : ComputableInPolyTime (fun _ : Unit × ℕ => (1 : ℕ))
        (encPair encUnit encUnary) encNat := ComputableInPolyTime.const 1
    have e1 : ComputableInPolyTime (fun p : Unit × ℕ => (0, 2 + 2 * p.2))
        (encPair encUnit encUnary) (encPair encNat encNat) :=
      ComputableInPolyTime.pair h0 hpos
    have e2 : ComputableInPolyTime (fun p : Unit × ℕ => (1, 2 + 2 * p.2 + 1))
        (encPair encUnit encUnary) (encPair encNat encNat) :=
      ComputableInPolyTime.pair h1 hneg
    have e3 : ComputableInPolyTime (fun p : Unit × ℕ => (2 + 2 * p.2, 2 + 2 * p.2 + 1))
        (encPair encUnit encUnary) (encPair encNat encNat) :=
      ComputableInPolyTime.pair hpos hneg
    have hnil : ComputableInPolyTime (fun _ : Unit × ℕ => ([] : List (ℕ × ℕ)))
        (encPair encUnit encUnary) (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.const []
    exact ComputableInPolyTime.cons' e1
      (ComputableInPolyTime.cons' e2 (ComputableInPolyTime.cons' e3 hnil))
  have hunit : ComputableInPolyTime (fun _ : CNF ℕ => ()) encCNF encUnit :=
    ComputableInPolyTime.const ()
  exact ComputableInPolyTime.flatMapWith hbody hunit hrange

private theorem poly_nfaTopDepEdges :
    ComputableInPolyTime
      (fun φ : CNF ℕ => nfaTopDepEdges (2 * φ.distinctVars.length + 2)
        (unsatDepEdges φ.distinctVars.length))
      encCNF (encList (encPair encNat encNat)) := by
  have hV : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hk : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length) encCNF encUnary :=
    ComputableInPolyTime.comp' (ComputableInPolyTime.length_list encNat) hV
  have hnumSigma_u :
      ComputableInPolyTime (fun φ : CNF ℕ => 2 * φ.distinctVars.length + 2) encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk)
      (ComputableInPolyTime.const 2)
  have hnumSigma :
      ComputableInPolyTime (fun φ : CNF ℕ => 2 * φ.distinctVars.length + 2) encCNF encNat :=
    poly_unary_to_binary hnumSigma_u
  have hdep_top :
      ComputableInPolyTime
        (fun φ : CNF ℕ =>
          (List.range (2 * φ.distinctVars.length + 2)).map
            fun a => (a, 2 * φ.distinctVars.length + 2))
        encCNF (encList (encPair encNat encNat)) := by
    have hrange : ComputableInPolyTime
        (fun φ : CNF ℕ => List.range (2 * φ.distinctVars.length + 2))
        encCNF (encList encUnary) :=
      ComputableInPolyTime.comp' ComputableInPolyTime.range hnumSigma_u
    have hmap : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2, p.1))
        (encPair encNat encUnary) (encPair encNat encNat) :=
      ComputableInPolyTime.pair
        (poly_unary_to_binary (ComputableInPolyTime.snd encNat encUnary))
        (ComputableInPolyTime.fst encNat encUnary)
    exact ComputableInPolyTime.mapWith hmap hnumSigma hrange
  exact ComputableInPolyTime.comp' (ComputableInPolyTime.listAppend (encPair encNat encNat))
    (ComputableInPolyTime.pair poly_unsatDepEdges hdep_top)

private theorem poly_unsatNFATrans :
    ComputableInPolyTime unsatNFATrans
      encCNF (encList (encPair encNat (encPair encNat encNat))) := by
  have hV : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hm : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    SAT.computableInPolyTime_length ComputableInPolyTime.id'
  have hclauseTrans :
      ComputableInPolyTime
        (fun φ : CNF ℕ =>
          φ.zipIdx.flatMap fun cj =>
            cj.1.map fun lit =>
              let idx := φ.distinctVars.idxOf lit.1
              (cj.2 + 1, if lit.2 then 2 + 2 * idx else 2 + 2 * idx + 1, cj.2 + 2))
        encCNF (encList (encPair encNat (encPair encNat encNat))) := by
    have hzip : ComputableInPolyTime (fun φ : CNF ℕ => φ.zipIdx)
        encCNF (encList (encPair (encList (encPair encNat encBool)) encUnary)) :=
      ComputableInPolyTime.zipIdx (encList (encPair encNat encBool))
    have hlitMap :
        ComputableInPolyTime
          (fun p : (List ℕ × ℕ) × Literal ℕ =>
            let idx := p.1.1.idxOf p.2.1
            (p.1.2 + 1, if p.2.2 then 2 + 2 * idx else 2 + 2 * idx + 1, p.1.2 + 2))
          (encPair (encPair (encList encNat) encUnary) (encPair encNat encBool))
          (encPair encNat (encPair encNat encNat)) := by
      let encP := encPair (encPair (encList encNat) encUnary) (encPair encNat encBool)
      have hVs : ComputableInPolyTime (fun p : (List ℕ × ℕ) × Literal ℕ => p.1.1)
          encP (encList encNat) :=
        ComputableInPolyTime.comp' (ComputableInPolyTime.fst (encList encNat) encUnary)
          (ComputableInPolyTime.fst _ _)
      have hj : ComputableInPolyTime (fun p : (List ℕ × ℕ) × Literal ℕ => p.1.2)
          encP encUnary :=
        ComputableInPolyTime.comp' (ComputableInPolyTime.snd (encList encNat) encUnary)
          (ComputableInPolyTime.fst _ _)
      have hv : ComputableInPolyTime (fun p : (List ℕ × ℕ) × Literal ℕ => p.2.1)
          encP encNat :=
        ComputableInPolyTime.comp' (ComputableInPolyTime.fst encNat encBool)
          (ComputableInPolyTime.snd _ _)
      have hpol : ComputableInPolyTime (fun p : (List ℕ × ℕ) × Literal ℕ => p.2.2)
          encP encBool :=
        ComputableInPolyTime.comp' (ComputableInPolyTime.snd encNat encBool)
          (ComputableInPolyTime.snd _ _)
      have hidx : ComputableInPolyTime (fun p : (List ℕ × ℕ) × Literal ℕ => p.1.1.idxOf p.2.1)
          encP encUnary :=
        ComputableInPolyTime.comp' (ComputableInPolyTime.idxOf encNat)
          (ComputableInPolyTime.pair hVs hv)
      have hpos_u : ComputableInPolyTime
          (fun p : (List ℕ × ℕ) × Literal ℕ => 2 + 2 * p.1.1.idxOf p.2.1) encP encUnary :=
        ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hidx)
      have hneg_u : ComputableInPolyTime
          (fun p : (List ℕ × ℕ) × Literal ℕ => 2 + 2 * p.1.1.idxOf p.2.1 + 1) encP encUnary :=
        ComputableInPolyTime.unary_add' hpos_u (ComputableInPolyTime.const 1)
      have hsym : ComputableInPolyTime
          (fun p : (List ℕ × ℕ) × Literal ℕ =>
            if p.2.2 then 2 + 2 * p.1.1.idxOf p.2.1 else 2 + 2 * p.1.1.idxOf p.2.1 + 1)
          encP encNat :=
        ComputableInPolyTime.ite' hpol (poly_unary_to_binary hpos_u) (poly_unary_to_binary hneg_u)
      have hj1 : ComputableInPolyTime (fun p : (List ℕ × ℕ) × Literal ℕ => p.1.2 + 1)
          encP encNat :=
        poly_unary_to_binary (ComputableInPolyTime.unary_add' hj (ComputableInPolyTime.const 1))
      have hj2 : ComputableInPolyTime (fun p : (List ℕ × ℕ) × Literal ℕ => p.1.2 + 2)
          encP encNat :=
        poly_unary_to_binary (ComputableInPolyTime.unary_add' hj (ComputableInPolyTime.const 2))
      have hsymj2 : ComputableInPolyTime
          (fun p : (List ℕ × ℕ) × Literal ℕ =>
            (if p.2.2 then 2 + 2 * p.1.1.idxOf p.2.1 else 2 + 2 * p.1.1.idxOf p.2.1 + 1,
              p.1.2 + 2))
          encP (encPair encNat encNat) :=
        ComputableInPolyTime.pair hsym hj2
      exact ComputableInPolyTime.pair hj1 hsymj2
    have hinner :
        ComputableInPolyTime
          (fun p : List ℕ × (Clause ℕ × ℕ) =>
            p.2.1.map fun lit =>
              let idx := p.1.idxOf lit.1
              (p.2.2 + 1, if lit.2 then 2 + 2 * idx else 2 + 2 * idx + 1, p.2.2 + 2))
          (encPair (encList encNat) (encPair (encList (encPair encNat encBool)) encUnary))
          (encList (encPair encNat (encPair encNat encNat))) := by
      let encQ := encPair (encList encNat) (encPair (encList (encPair encNat encBool)) encUnary)
      have hpar : ComputableInPolyTime (fun p : List ℕ × (Clause ℕ × ℕ) => (p.1, p.2.2))
          encQ (encPair (encList encNat) encUnary) :=
        ComputableInPolyTime.pair (ComputableInPolyTime.fst _ _)
          (ComputableInPolyTime.comp' (ComputableInPolyTime.snd _ _)
            (ComputableInPolyTime.snd _ _))
      have hlist : ComputableInPolyTime (fun p : List ℕ × (Clause ℕ × ℕ) => p.2.1)
          encQ (encList (encPair encNat encBool)) :=
        ComputableInPolyTime.comp' (ComputableInPolyTime.fst _ _)
          (ComputableInPolyTime.snd _ _)
      exact ComputableInPolyTime.mapWith hlitMap hpar hlist
    exact ComputableInPolyTime.flatMapWith hinner hV hzip
  let encT := encPair encNat (encPair encNat encNat)
  have he1 : ComputableInPolyTime (fun _ : CNF ℕ => (0, 0, 1)) encCNF encT :=
    ComputableInPolyTime.const (0, 0, 1)
  have h10 : ComputableInPolyTime (fun _ : CNF ℕ => (1, 0)) encCNF (encPair encNat encNat) :=
    ComputableInPolyTime.const (1, 0)
  have he2 : ComputableInPolyTime (fun φ : CNF ℕ => (φ.length + 1, 1, 0)) encCNF encT :=
    ComputableInPolyTime.pair
      (poly_unary_to_binary (ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)))
      h10
  exact ComputableInPolyTime.cons' he1 (ComputableInPolyTime.cons' he2 hclauseTrans)

private theorem poly_nfaTopTrans :
    ComputableInPolyTime
      (fun φ : CNF ℕ => nfaTopTrans (2 * φ.distinctVars.length + 2) (unsatNFATrans φ))
      encCNF
      (encList (encPair encNat (encPair encNat (encPair (encList encNat) encNat)))) := by
  have hV : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hk : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length) encCNF encUnary :=
    ComputableInPolyTime.comp' (ComputableInPolyTime.length_list encNat) hV
  have hnumSigma :
      ComputableInPolyTime (fun φ : CNF ℕ => 2 * φ.distinctVars.length + 2) encCNF encNat :=
    poly_unary_to_binary
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk)
        (ComputableInPolyTime.const 2))
  have hmap :
      ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ × ℕ) => (p.2.1, p.1, [p.2.2.1, p.1], p.2.2.2))
        (encPair encNat (encPair encNat (encPair encNat encNat)))
        (encPair encNat (encPair encNat (encPair (encList encNat) encNat))) := by
    let encP := encPair encNat (encPair encNat (encPair encNat encNat))
    have htop : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) => p.1) encP encNat :=
      ComputableInPolyTime.fst _ _
    have hp : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) => p.2.1) encP encNat :=
      ComputableInPolyTime.comp' (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    have ha : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) => p.2.2.1) encP encNat :=
      ComputableInPolyTime.comp' (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.comp' (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.snd _ _))
    have hq : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) => p.2.2.2) encP encNat :=
      ComputableInPolyTime.comp' (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.comp' (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.snd _ _))
    have hnilN : ComputableInPolyTime (fun _ : ℕ × (ℕ × ℕ × ℕ) => ([] : List ℕ))
        encP (encList encNat) := ComputableInPolyTime.const []
    have hw : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) => [p.2.2.1, p.1])
        encP (encList encNat) :=
      ComputableInPolyTime.cons' ha (ComputableInPolyTime.cons' htop hnilN)
    have hwq : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) => ([p.2.2.1, p.1], p.2.2.2))
        encP (encPair (encList encNat) encNat) :=
      ComputableInPolyTime.pair hw hq
    have htopwq : ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ × ℕ) => (p.1, [p.2.2.1, p.1], p.2.2.2))
        encP (encPair encNat (encPair (encList encNat) encNat)) :=
      ComputableInPolyTime.pair htop hwq
    exact ComputableInPolyTime.pair hp htopwq
  exact ComputableInPolyTime.mapWith hmap hnumSigma poly_unsatNFATrans

theorem computableInPolyTime_unsatToTPDS :
    ComputableInPolyTime unsatToTPDS encCNF encFinTPDS := by
  have hV : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hk : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length) encCNF encUnary :=
    ComputableInPolyTime.comp' (ComputableInPolyTime.length_list encNat) hV
  have hm : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    SAT.computableInPolyTime_length ComputableInPolyTime.id'
  have hnumStates : ComputableInPolyTime (fun φ : CNF ℕ => φ.length + 2) encCNF encNat :=
    poly_unary_to_binary (ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 2))
  have hnumSigma_u :
      ComputableInPolyTime (fun φ : CNF ℕ => 2 * φ.distinctVars.length + 2) encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk)
      (ComputableInPolyTime.const 2)
  have hnumAlpha :
      ComputableInPolyTime (fun φ : CNF ℕ => 2 * φ.distinctVars.length + 2 + 1) encCNF encNat :=
    poly_unary_to_binary
      (ComputableInPolyTime.unary_add' hnumSigma_u (ComputableInPolyTime.const 1))
  have h12 : ComputableInPolyTime
      (fun φ : CNF ℕ => (φ.length + 2, 2 * φ.distinctVars.length + 2 + 1))
      encCNF (encPair encNat encNat) :=
    ComputableInPolyTime.pair hnumStates hnumAlpha
  have h34 : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (nfaTopDepEdges (2 * φ.distinctVars.length + 2) (unsatDepEdges φ.distinctVars.length),
          nfaTopTrans (2 * φ.distinctVars.length + 2) (unsatNFATrans φ)))
      encCNF
      (encPair (encList (encPair encNat encNat))
        (encList (encPair encNat (encPair encNat (encPair (encList encNat) encNat))))) :=
    ComputableInPolyTime.pair poly_nfaTopDepEdges poly_nfaTopTrans
  have htuple :
      ComputableInPolyTime
        (fun φ : CNF ℕ =>
          ((φ.length + 2, 2 * φ.distinctVars.length + 2 + 1),
            (nfaTopDepEdges (2 * φ.distinctVars.length + 2) (unsatDepEdges φ.distinctVars.length),
              nfaTopTrans (2 * φ.distinctVars.length + 2) (unsatNFATrans φ))))
        encCNF
        (encPair (encPair encNat encNat)
          (encPair (encList (encPair encNat encNat))
            (encList (encPair encNat (encPair encNat (encPair (encList encNat) encNat)))))) :=
    ComputableInPolyTime.pair h12 h34
  have hwrap :
      ComputableInPolyTime
        (fun t : (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ × List ℕ × ℕ)) =>
          (⟨t.1.1, t.1.2, t.2.1, t.2.2⟩ : FinTPDS))
        (encPair (encPair encNat encNat)
          (encPair (encList (encPair encNat encNat))
            (encList (encPair encNat (encPair encNat (encPair (encList encNat) encNat))))))
        encFinTPDS :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hres := ComputableInPolyTime.comp' hwrap htuple
  exact hres

/-- **Proposition (`main.tex` lines 554–583)**: deciding loop-connectedness on the class of
saturated tPDSs is coNP-hard. -/
theorem proposition_loopConnected_coNPHard_saturated :
    coNPHard encSaturatedTPDS { P : SaturatedTPDS | P.1.IsLoopConnectedTPDS } := by
  refine CookLevin.UNSAT_coNPComplete.2.trans ?_
  refine ⟨fun φ => ⟨unsatToTPDS φ, isTPDS_nfaToTPDS _ _ _ _, isSaturated_nfaToTPDS _ _ _ _⟩,
    ?_, fun φ => unsat_iff_isLoopConnected_unsatToTPDS φ⟩
  exact computableInPolyTime_unsatToTPDS

/-- **Proposition (`main.tex` lines 554–583, flat `FinTPDS` formulation)**: deciding whether a
`FinTPDS` is a saturated loop-connected tPDS is coNP-hard. -/
theorem proposition_loopConnected_coNPHard :
    coNPHard encFinTPDS
      { P : FinTPDS |
        P.toPushdownSystem.IsTPDS ∧ P.toPushdownSystem.IsSaturated ∧ P.IsLoopConnectedTPDS } := by
  refine CookLevin.UNSAT_coNPComplete.2.trans ?_
  refine ⟨unsatToTPDS, computableInPolyTime_unsatToTPDS, fun φ => ?_⟩
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨isTPDS_nfaToTPDS _ _ _ _, isSaturated_nfaToTPDS _ _ _ _,
      (unsat_iff_isLoopConnected_unsatToTPDS φ).mp h⟩,
    fun ⟨_, _, h⟩ => (unsat_iff_isLoopConnected_unsatToTPDS φ).mpr h⟩

end Papers.arxiv_2507_15733
