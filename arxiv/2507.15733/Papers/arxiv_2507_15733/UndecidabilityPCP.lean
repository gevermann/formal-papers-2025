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

public import Papers.arxiv_2507_15733.FOSyntaxPrimrec
public import Mathlib.Computability.RE
public import CslibFrontier.Computability.PostCorrespondence.Basic
import CslibFrontier.Computability.PostCorrespondence.Undecidable

/-!
# Undecidability of the Uniform First-Order Theory for General tPDSs (`E-undecidable`)

This module formalizes **Example `E-undecidable`** in Section 2.2 of Dietrich Kuske,
*The theory of reachability in trace-pushdown systems* (`arXiv:2507.15733`,
`main.tex`, lines 393–474): the first-order theory of `ConfGraph(𝒫)`
(and of `𝒮(𝒫)`) is not uniformly decidable over the class of all trace-pushdown systems.

We formalize:
1. Kuske's 4-state, 5-letter tPDS `pcpTPDS I` over `Σ = {a, b, a', b', ⊤}` for a binary PCP
   instance `I : List (Domino Bool)`, proving `isTPDS_pcpTPDS` and `primrec_pcpTPDS`.
2. The exact characterization of Kuske's existential sentence `pcpConfSentence`: it holds in
   `ConfGraph(pcpTPDS I)` if and only if `I` has a solution whose common word is *nonempty*.
3. A compiling counterexample witness `example_undecidable_empty_domino_counterexample` showing
   that the empty-domino instance `I₀ = [⟨[], []⟩]` is `Solvable` yet does not satisfy
   `pcpConfSentence` (a minor boundary slip in `main.tex` lines 403–473 when empty dominoes are
   permitted), together with the sharp repaired equivalence
   `solvable_iff_emptyDomino_or_pcpConfSentence`.
4. Unconditional undecidability (`¬ ∃ decide, Computable decide ∧ ...`) for the uniform
   first-order theories of both `ConfGraph(𝒫)` and `𝒮(𝒫)` over all tPDSs, reduced directly from
   `Cslib.PostCorrespondence.not_computablePred_solvable_bool`.
5. A non-degenerate joint-hypothesis witness `nonvacuity_loopConnectedTPDS_witness` of a 2-state,
   3-letter loop-connected tPDS with non-trivial concurrency and nontrivial transitions.
-/

public section

namespace Papers.arxiv_2507_15733

open FirstOrder Cslib.PostCorrespondence

/-! ### Auxiliary Formula Connectives and `Primrec` Helper -/

/-- Negation `¬ φ = φ → ⊥` in `ConfFOFormula`. -/
@[expose] def ConfFOFormula.not (φ : ConfFOFormula) : ConfFOFormula :=
  .imp φ .falsum

/-- Conjunction `φ ∧ ψ` in `ConfFOFormula`. -/
@[expose] def ConfFOFormula.and (φ ψ : ConfFOFormula) : ConfFOFormula :=
  (φ.imp ψ.not).not

/-- Existential quantification `∃ x, φ` in `ConfFOFormula`. -/
@[expose] def ConfFOFormula.ex (φ : ConfFOFormula) : ConfFOFormula :=
  (ConfFOFormula.all φ.not).not

private theorem ConfFOFormula.realize_and (P : FinTPDS) (exA : Option ℕ)
    (exR : List P.toPushdownSystem.Conf → Prop) {n : ℕ} (φ ψ : ConfFOFormula)
    (h : (φ.and ψ).Valid P.numStates P.numAlpha exA n)
    (xs : Fin n → P.toPushdownSystem.Conf) :
    (φ.and ψ).Realize P exA exR h xs ↔
      φ.Realize P exA exR h.1.1 xs ∧ ψ.Realize P exA exR h.1.2.1 xs := by
  simp only [ConfFOFormula.and, ConfFOFormula.not, ConfFOFormula.realize_imp,
    ConfFOFormula.realize_falsum]
  tauto

private theorem ConfFOFormula.realize_ex (P : FinTPDS) (exA : Option ℕ)
    (exR : List P.toPushdownSystem.Conf → Prop) {n : ℕ} (φ : ConfFOFormula)
    (h : φ.ex.Valid P.numStates P.numAlpha exA n) (xs : Fin n → P.toPushdownSystem.Conf) :
    (φ.ex).Realize P exA exR h xs ↔
      ∃ c : P.toPushdownSystem.Conf, φ.Realize P exA exR h.1.1 (Fin.snoc xs c) := by
  simp only [ConfFOFormula.ex, ConfFOFormula.not, ConfFOFormula.realize_imp,
    ConfFOFormula.realize_falsum, ConfFOFormula.realize_all]
  exact ⟨fun h => Classical.byContradiction fun hne => h fun c hc => hne ⟨c, hc⟩,
    fun ⟨c, hc⟩ hall => hall c hc⟩

private theorem primrec_list_flatMap_pcp {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {f : α → β → List γ} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec fun a => (l a).flatMap (f a) := by
  have h : Primrec fun a =>
      (l a).foldr (fun b acc => f a b ++ acc) ([] : List γ) :=
    Primrec.list_foldr hl (Primrec.const [])
      (Primrec.list_append.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons b bs ih => simp [List.flatMap_cons, ih]

/-! ### Kuske's PCP-to-tPDS Construction (`main.tex` lines 395–439) -/

/-- Dependence edges on `Σ = {a=0, b=1, a'=2, b'=3, ⊤=4}`: `{a, b}² ∪ {a', b'}² ∪ (Σ × {⊤})`. -/
@[expose] def pcpDepEdges : List (ℕ × ℕ) :=
  [(0, 1), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4)]

/-- Map a bit to `{a=0, b=1}`. -/
@[expose] def boolToAB (x : Bool) : ℕ := if x then 0 else 1

/-- Map a bit to `{a'=2, b'=3}` (homomorphism `f`). -/
@[expose] def boolToAB' (x : Bool) : ℕ := if x then 2 else 3

/-- Numeric word `uᵢ f(vᵢ) ⊤` associated to a binary domino `(uᵢ, vᵢ)`. -/
@[expose] def encodeDominoWord (d : Domino Bool) : List ℕ :=
  d.top.map boolToAB ++ d.bottom.map boolToAB' ++ [4]

/-- Kuske's 4-state, 5-letter tPDS `𝒫(I)` (`main.tex` lines 413–424), with states
`ι = 0, p = 1, q = 2, r = 3` and alphabet `a = 0, b = 1, a' = 2, b' = 3, ⊤ = 4`. -/
@[expose] def pcpTPDS (I : List (Domino Bool)) : FinTPDS where
  numStates := 4
  numAlpha := 5
  depEdges := pcpDepEdges
  trans :=
    (I.flatMap fun d => [(0, 4, encodeDominoWord d, 1), (1, 4, encodeDominoWord d, 1)]) ++
      [(1, 4, [4], 3), (0, 4, [0, 2, 4], 2), (0, 4, [1, 3, 4], 2),
       (2, 4, [0, 2, 4], 2), (2, 4, [1, 3, 4], 2), (2, 4, [4], 3)]

/-- Kuske's existential configuration-graph sentence `φ` (`main.tex` lines 433–438):
`∃ c₁ c₂ c₃, state_p(c₁) ∧ state_q(c₂) ∧ state_r(c₃) ∧ (ι, [⊤]) ⊢* c₁ ∧ c₁ ⊢* c₃ ∧
(ι, [⊤]) ⊢* c₂ ∧ c₂ ⊢* c₃`. -/
@[expose] def pcpConfSentence : ConfFOFormula :=
  ConfFOFormula.ex (ConfFOFormula.ex (ConfFOFormula.ex
    (ConfFOFormula.and (.state 1 (.var 0))
      (ConfFOFormula.and (.state 2 (.var 1))
        (ConfFOFormula.and (.state 3 (.var 2))
          (ConfFOFormula.and (.reach (.const 0 [4]) (.var 0))
            (ConfFOFormula.and (.reach (.var 0) (.var 2))
              (ConfFOFormula.and (.reach (.const 0 [4]) (.var 1))
                (.reach (.var 1) (.var 2))))))))))

/-- The translated sentence in `𝒮(𝒫)` corresponding to `pcpConfSentence`. -/
@[expose] def pcpTraceSentence : TraceFOFormula :=
  translateConfFOFormula 4 .none [] pcpConfSentence

theorem primrec_pcpTPDS : Primrec pcpTPDS := by
  have hab : Primrec boolToAB :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
      (Primrec.const 0) (Primrec.const 1) |>.of_eq fun b => by cases b <;> rfl
  have hab' : Primrec boolToAB' :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
      (Primrec.const 2) (Primrec.const 3) |>.of_eq fun b => by cases b <;> rfl
  have hdom : Primrec encodeDominoWord :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_map Domino.primrec_top (hab.comp Primrec.snd).to₂)
        (Primrec.list_map Domino.primrec_bottom (hab'.comp Primrec.snd).to₂))
      (Primrec.const [4])
  have hflat : Primrec fun I : List (Domino Bool) =>
      I.flatMap fun d => [(0, 4, encodeDominoWord d, 1), (1, 4, encodeDominoWord d, 1)] := by
    refine primrec_list_flatMap_pcp Primrec.id ?_
    unfold Primrec₂
    have hw : Primrec fun p : List (Domino Bool) × Domino Bool => encodeDominoWord p.2 :=
      hdom.comp Primrec.snd
    have ht0 : Primrec fun p : List (Domino Bool) × Domino Bool =>
        (0, 4, encodeDominoWord p.2, 1) :=
      (Primrec.const 0).pair ((Primrec.const 4).pair (hw.pair (Primrec.const 1)))
    have ht1 : Primrec fun p : List (Domino Bool) × Domino Bool =>
        (1, 4, encodeDominoWord p.2, 1) :=
      (Primrec.const 1).pair ((Primrec.const 4).pair (hw.pair (Primrec.const 1)))
    exact Primrec.list_cons.comp ht0
      (Primrec.list_cons.comp ht1 (Primrec.const ([] : List (ℕ × ℕ × List ℕ × ℕ))))
  have htr : Primrec fun I : List (Domino Bool) => (pcpTPDS I).trans :=
    Primrec.list_append.comp hflat
      (Primrec.const [(1, 4, [4], 3), (0, 4, [0, 2, 4], 2), (0, 4, [1, 3, 4], 2),
        (2, 4, [0, 2, 4], 2), (2, 4, [1, 3, 4], 2), (2, 4, [4], 3)])
  exact FinTPDS.primrec_mk (Primrec.const 4) (Primrec.const 5) (Primrec.const pcpDepEdges) htr

/-! ### Dependence, Transitions, and `IsTPDS` for `pcpTPDS` -/

private def pcpSt0 (I : List (Domino Bool)) : Fin (pcpTPDS I).numStates := ⟨0, show 0 < 4 by decide⟩
private def pcpSt1 (I : List (Domino Bool)) : Fin (pcpTPDS I).numStates := ⟨1, show 1 < 4 by decide⟩
private def pcpSt2 (I : List (Domino Bool)) : Fin (pcpTPDS I).numStates := ⟨2, show 2 < 4 by decide⟩
private def pcpSt3 (I : List (Domino Bool)) : Fin (pcpTPDS I).numStates := ⟨3, show 3 < 4 by decide⟩

private def pcpAB (I : List (Domino Bool)) (x : Bool) : Fin (pcpTPDS I).numAlpha :=
  if x then ⟨0, show 0 < 5 by decide⟩ else ⟨1, show 1 < 5 by decide⟩

private def pcpAB' (I : List (Domino Bool)) (x : Bool) : Fin (pcpTPDS I).numAlpha :=
  if x then ⟨2, show 2 < 5 by decide⟩ else ⟨3, show 3 < 5 by decide⟩

private def pcpTop (I : List (Domino Bool)) : Fin (pcpTPDS I).numAlpha := ⟨4, show 4 < 5 by decide⟩

private theorem pcpAB_val (I : List (Domino Bool)) (x : Bool) :
    (pcpAB I x).val = boolToAB x := by cases x <;> rfl

private theorem pcpAB'_val (I : List (Domino Bool)) (x : Bool) :
    (pcpAB' I x).val = boolToAB' x := by cases x <;> rfl

private theorem pcpDep_rel_iff (I : List (Domino Bool)) (c d : Fin (pcpTPDS I).numAlpha) :
    (pcpTPDS I).toDependenceAlphabet.rel c d ↔
      (c.val < 2 ∧ d.val < 2) ∨ (2 ≤ c.val ∧ c.val < 4 ∧ 2 ≤ d.val ∧ d.val < 4) ∨
      c.val = 4 ∨ d.val = 4 := by
  have hall : ∀ a b : Fin 5,
      ((a.val == b.val) || pcpDepEdges.contains (a.val, b.val) ||
        pcpDepEdges.contains (b.val, a.val)) = true ↔
        (a.val < 2 ∧ b.val < 2) ∨ (2 ≤ a.val ∧ a.val < 4 ∧ 2 ≤ b.val ∧ b.val < 4) ∨
        a.val = 4 ∨ b.val = 4 := by decide
  exact hall ⟨c.val, c.isLt⟩ ⟨d.val, d.isLt⟩

private theorem pcpDep_rel_top (I : List (Domino Bool)) (c : Fin (pcpTPDS I).numAlpha) :
    (pcpTPDS I).toDependenceAlphabet.rel (pcpTop I) c :=
  (pcpDep_rel_iff I (pcpTop I) c).mpr (Or.inr (Or.inr (Or.inl rfl)))

private theorem pcpDep_indep_ab_ab' (I : List (Domino Bool)) (x y : Bool) :
    (pcpTPDS I).toDependenceAlphabet.indep (pcpAB I x) (pcpAB' I y) := by
  rw [DependenceAlphabet.indep_iff_not_rel, pcpDep_rel_iff]
  cases x <;> cases y <;> simp [pcpAB, pcpAB']

private theorem mem_transitions_pcpTPDS (I : List (Domino Bool))
    {p q : Fin (pcpTPDS I).numStates} {a : Fin (pcpTPDS I).numAlpha}
    {w : List (Fin (pcpTPDS I).numAlpha)} :
    (p, a, w, q) ∈ (pcpTPDS I).toPushdownSystem.transitions ↔
      a = pcpTop I ∧
        ((∃ d ∈ I, (p = pcpSt0 I ∨ p = pcpSt1 I) ∧ q = pcpSt1 I ∧
            w = d.top.map (pcpAB I) ++ d.bottom.map (pcpAB' I) ++ [pcpTop I]) ∨
         (p = pcpSt1 I ∧ q = pcpSt3 I ∧ w = [pcpTop I]) ∨
         ((p = pcpSt0 I ∨ p = pcpSt2 I) ∧ q = pcpSt2 I ∧
            ∃ x : Bool, w = [pcpAB I x, pcpAB' I x, pcpTop I]) ∨
         (p = pcpSt2 I ∧ q = pcpSt3 I ∧ w = [pcpTop I])) := by
  rw [FinTPDS.mem_transitions_toPushdownSystem]
  simp only [pcpTPDS, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq]
  have hmap_eq : ∀ (u v : List (Fin (pcpTPDS I).numAlpha)), u.map Fin.val = v.map Fin.val ↔ u = v :=
    fun u v => ⟨fun h => List.map_injective_iff.mpr Fin.val_injective h, fun h => congrArg _ h⟩
  have henc_val : ∀ d : Domino Bool,
      encodeDominoWord d =
        (d.top.map (pcpAB I) ++ d.bottom.map (pcpAB' I) ++ [pcpTop I]).map Fin.val := by
    intro d
    simp only [encodeDominoWord, List.map_append, List.map_map, List.map_cons, List.map_nil]
    congr 1; congr 1
    · exact List.map_congr_left fun x _ => (pcpAB_val I x).symm
    · exact List.map_congr_left fun x _ => (pcpAB'_val I x).symm
  constructor
  · rintro (⟨d, hd, ⟨hp, ha, hw, hq⟩ | ⟨hp, ha, hw, hq⟩⟩ |
        ⟨hp, ha, hw, hq⟩ | ⟨hp, ha, hw, hq⟩ | ⟨hp, ha, hw, hq⟩ |
        ⟨hp, ha, hw, hq⟩ | ⟨hp, ha, hw, hq⟩ | ⟨hp, ha, hw, hq⟩)
    · refine ⟨Fin.ext ha, Or.inl ⟨d, hd, Or.inl (Fin.ext hp), Fin.ext hq, ?_⟩⟩
      exact (hmap_eq _ _).mp (hw.trans (henc_val d))
    · refine ⟨Fin.ext ha, Or.inl ⟨d, hd, Or.inr (Fin.ext hp), Fin.ext hq, ?_⟩⟩
      exact (hmap_eq _ _).mp (hw.trans (henc_val d))
    · refine ⟨Fin.ext ha, Or.inr (Or.inl ⟨Fin.ext hp, Fin.ext hq, ?_⟩)⟩
      exact (hmap_eq _ [pcpTop I]).mp hw
    · refine ⟨Fin.ext ha, Or.inr (Or.inr (Or.inl ⟨Or.inl (Fin.ext hp), Fin.ext hq, true, ?_⟩))⟩
      exact (hmap_eq _ [pcpAB I true, pcpAB' I true, pcpTop I]).mp hw
    · refine ⟨Fin.ext ha, Or.inr (Or.inr (Or.inl ⟨Or.inl (Fin.ext hp), Fin.ext hq, false, ?_⟩))⟩
      exact (hmap_eq _ [pcpAB I false, pcpAB' I false, pcpTop I]).mp hw
    · refine ⟨Fin.ext ha, Or.inr (Or.inr (Or.inl ⟨Or.inr (Fin.ext hp), Fin.ext hq, true, ?_⟩))⟩
      exact (hmap_eq _ [pcpAB I true, pcpAB' I true, pcpTop I]).mp hw
    · refine ⟨Fin.ext ha, Or.inr (Or.inr (Or.inl ⟨Or.inr (Fin.ext hp), Fin.ext hq, false, ?_⟩))⟩
      exact (hmap_eq _ [pcpAB I false, pcpAB' I false, pcpTop I]).mp hw
    · refine ⟨Fin.ext ha, Or.inr (Or.inr (Or.inr ⟨Fin.ext hp, Fin.ext hq, ?_⟩))⟩
      exact (hmap_eq _ [pcpTop I]).mp hw
  · rintro ⟨rfl, ⟨d, hd, rfl | rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl | rfl, rfl, x, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · exact Or.inl ⟨d, hd, Or.inl ⟨rfl, rfl, (henc_val d).symm, rfl⟩⟩
    · exact Or.inl ⟨d, hd, Or.inr ⟨rfl, rfl, (henc_val d).symm, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    · cases x
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
    · cases x
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))))

/-- `pcpTPDS I` is always a valid trace-pushdown system (`main.tex` line 415). -/
theorem isTPDS_pcpTPDS (I : List (Domino Bool)) :
    (pcpTPDS I).IsTPDS := by
  rw [FinTPDS.isTPDS_iff]
  exact
    { dep_subset := by
        intro p a w q htr c _
        obtain ⟨rfl, _⟩ := (mem_transitions_pcpTPDS I).mp htr
        exact (DependenceAlphabet.mem_depOf _).mpr (pcpDep_rel_top I c)
      commute := by
        intro p a v q b w r h1 h2 hind
        obtain ⟨rfl, _⟩ := (mem_transitions_pcpTPDS I).mp h1
        obtain ⟨rfl, _⟩ := (mem_transitions_pcpTPDS I).mp h2
        exact False.elim (hind.not_rel (DependenceAlphabet.refl _ _)) }

/-! ### Trace Algebra and Reachability Characterization of `pcpTPDS I` -/

private theorem pcp_trace_comm_ab_ab' (I : List (Domino Bool)) (u v : List Bool) :
    (pcpTPDS I).toPushdownSystem.D.toTrace (u.map (pcpAB I)) *
      (pcpTPDS I).toPushdownSystem.D.toTrace (v.map (pcpAB' I)) =
      (pcpTPDS I).toPushdownSystem.D.toTrace (v.map (pcpAB' I)) *
        (pcpTPDS I).toPushdownSystem.D.toTrace (u.map (pcpAB I)) := by
  apply DependenceAlphabet.mul_comm_of_traceIndep
  rw [DependenceAlphabet.traceIndep_iff]
  intro c hc d hd
  rw [DependenceAlphabet.mem_traceAlph_toTrace, List.mem_map] at hc hd
  obtain ⟨x, _, rfl⟩ := hc
  obtain ⟨y, _, rfl⟩ := hd
  exact pcpDep_indep_ab_ab' I x y

private theorem pcp_trace_pair_eq_iff (I : List (Domino Bool)) (u₁ v₁ u₂ v₂ : List Bool) :
    (pcpTPDS I).toDependenceAlphabet.toTrace
        (u₁.map (pcpAB I) ++ v₁.map (pcpAB' I) ++ [pcpTop I]) =
      (pcpTPDS I).toDependenceAlphabet.toTrace
        (u₂.map (pcpAB I) ++ v₂.map (pcpAB' I) ++ [pcpTop I]) ↔
      u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro heq
    rw [DependenceAlphabet.toTrace_eq_iff_filter_pair_eq] at heq
    let a0 : Fin (pcpTPDS I).numAlpha := pcpAB I true
    let a1 : Fin (pcpTPDS I).numAlpha := pcpAB I false
    let b0 : Fin (pcpTPDS I).numAlpha := pcpAB' I true
    let b1 : Fin (pcpTPDS I).numAlpha := pcpAB' I false
    have hab := heq a0 a1
      ((pcpDep_rel_iff I a0 a1).mpr (Or.inl ⟨by simp [a0, pcpAB], by simp [a1, pcpAB]⟩))
    have hab' := heq b0 b1
      ((pcpDep_rel_iff I b0 b1).mpr (Or.inr (Or.inl
        ⟨by simp [b0, pcpAB'], by simp [b0, pcpAB'], by simp [b1, pcpAB'], by simp [b1, pcpAB']⟩)))
    have hf1 : ∀ (u v : List Bool),
        (u.map (pcpAB I) ++ v.map (pcpAB' I) ++ [pcpTop I]).filter
          (fun c : Fin (pcpTPDS I).numAlpha => decide (c = a0 ∨ c = a1)) = u.map (pcpAB I) := by
      intro u v
      rw [List.filter_append, List.filter_append]
      have h1 : (u.map (pcpAB I)).filter (fun c => decide (c = a0 ∨ c = a1)) = u.map (pcpAB I) := by
        rw [List.filter_eq_self]
        intro c hc
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
        cases x <;> simp [a0, a1]
      have h2 : (v.map (pcpAB' I)).filter (fun c => decide (c = a0 ∨ c = a1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c hc
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
        cases x <;> simp [a0, a1, pcpAB, pcpAB', Fin.ext_iff]
      have h3 : [pcpTop I].filter (fun c => decide (c = a0 ∨ c = a1)) = [] := by
        simp [a0, a1, pcpAB, pcpTop, Fin.ext_iff]
      rw [h1, h2, h3, List.append_nil, List.append_nil]
    have hf2 : ∀ (u v : List Bool),
        (u.map (pcpAB I) ++ v.map (pcpAB' I) ++ [pcpTop I]).filter
          (fun c : Fin (pcpTPDS I).numAlpha => decide (c = b0 ∨ c = b1)) = v.map (pcpAB' I) := by
      intro u v
      rw [List.filter_append, List.filter_append]
      have h1 : (u.map (pcpAB I)).filter (fun c => decide (c = b0 ∨ c = b1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c hc
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
        cases x <;> simp [b0, b1, pcpAB, pcpAB', Fin.ext_iff]
      have h2 : (v.map (pcpAB' I)).filter (fun c => decide (c = b0 ∨ c = b1)) =
          v.map (pcpAB' I) := by
        rw [List.filter_eq_self]
        intro c hc
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
        cases x <;> simp [b0, b1]
      have h3 : [pcpTop I].filter (fun c => decide (c = b0 ∨ c = b1)) = [] := by
        simp [b0, b1, pcpAB', pcpTop, Fin.ext_iff]
      rw [h1, h2, h3, List.nil_append, List.append_nil]
    rw [hf1, hf1] at hab
    rw [hf2, hf2] at hab'
    have hinj1 : Function.Injective (pcpAB I) := fun x y h => by
      cases x <;> cases y <;> simp_all [pcpAB, Fin.ext_iff]
    have hinj2 : Function.Injective (pcpAB' I) := fun x y h => by
      cases x <;> cases y <;> simp_all [pcpAB', Fin.ext_iff]
    exact ⟨List.map_injective_iff.mpr hinj1 hab, List.map_injective_iff.mpr hinj2 hab'⟩
  · rintro ⟨rfl, rfl⟩; rfl

private def pcpPairTrace (I : List (Domino Bool)) (u v : List Bool) :
    (pcpTPDS I).toPushdownSystem.D.TraceMonoid :=
  (pcpTPDS I).toPushdownSystem.D.toTrace (u.map (pcpAB I) ++ v.map (pcpAB' I) ++ [pcpTop I])

private theorem pcpPairTrace_append (I : List (Domino Bool)) (u₁ v₁ u₂ v₂ : List Bool) :
    (pcpTPDS I).toPushdownSystem.D.toTrace (u₁.map (pcpAB I) ++ v₁.map (pcpAB' I)) *
      (pcpTPDS I).toPushdownSystem.D.toTrace
        (u₂.map (pcpAB I) ++ v₂.map (pcpAB' I) ++ [pcpTop I]) =
      pcpPairTrace I (u₁ ++ u₂) (v₁ ++ v₂) := by
  let D := (pcpTPDS I).toPushdownSystem.D
  change D.toTrace (u₁.map (pcpAB I) ++ v₁.map (pcpAB' I)) *
      D.toTrace (u₂.map (pcpAB I) ++ v₂.map (pcpAB' I) ++ [pcpTop I]) =
    D.toTrace ((u₁ ++ u₂).map (pcpAB I) ++ (v₁ ++ v₂).map (pcpAB' I) ++ [pcpTop I])
  simp only [List.map_append]
  rw [D.toTrace_append, D.toTrace_append, D.toTrace_append, D.toTrace_append, D.toTrace_append,
    D.toTrace_append, D.toTrace_append]
  have hcomm := pcp_trace_comm_ab_ab' I u₂ v₁
  calc D.toTrace (u₁.map (pcpAB I)) * D.toTrace (v₁.map (pcpAB' I)) *
        (D.toTrace (u₂.map (pcpAB I)) * D.toTrace (v₂.map (pcpAB' I)) * D.toTrace [pcpTop I])
      = D.toTrace (u₁.map (pcpAB I)) *
          (D.toTrace (v₁.map (pcpAB' I)) * D.toTrace (u₂.map (pcpAB I))) *
          D.toTrace (v₂.map (pcpAB' I)) * D.toTrace [pcpTop I] := by simp only [mul_assoc]
    _ = D.toTrace (u₁.map (pcpAB I)) *
          (D.toTrace (u₂.map (pcpAB I)) * D.toTrace (v₁.map (pcpAB' I))) *
          D.toTrace (v₂.map (pcpAB' I)) * D.toTrace [pcpTop I] := by rw [← hcomm]
    _ = D.toTrace (u₁.map (pcpAB I)) * D.toTrace (u₂.map (pcpAB I)) *
          (D.toTrace (v₁.map (pcpAB' I)) * D.toTrace (v₂.map (pcpAB' I))) *
          D.toTrace [pcpTop I] := by simp only [mul_assoc]

private theorem pcp_step_from_pair (I : List (Domino Bool))
    {s₁ s₂ : Fin (pcpTPDS I).numStates} {u v : List Bool}
    {t₂ : (pcpTPDS I).toPushdownSystem.D.TraceMonoid}
    (hstep : (pcpTPDS I).toPushdownSystem.Step (s₁, pcpPairTrace I u v) (s₂, t₂)) :
    (∃ d ∈ I, (s₁ = pcpSt0 I ∨ s₁ = pcpSt1 I) ∧ s₂ = pcpSt1 I ∧
      t₂ = pcpPairTrace I (u ++ d.top) (v ++ d.bottom)) ∨
    (s₁ = pcpSt1 I ∧ s₂ = pcpSt3 I ∧ t₂ = pcpPairTrace I u v) ∨
    ((s₁ = pcpSt0 I ∨ s₁ = pcpSt2 I) ∧ s₂ = pcpSt2 I ∧
      ∃ x : Bool, t₂ = pcpPairTrace I (u ++ [x]) (v ++ [x])) ∨
    (s₁ = pcpSt2 I ∧ s₂ = pcpSt3 I ∧ t₂ = pcpPairTrace I u v) := by
  rw [PushdownSystem.step_iff] at hstep
  obtain ⟨a, w, htr, x, hx1, hx2⟩ := hstep
  obtain ⟨rfl, hcases⟩ := (mem_transitions_pcpTPDS I).mp htr
  have hx : x = (pcpTPDS I).toPushdownSystem.D.toTrace (u.map (pcpAB I) ++ v.map (pcpAB' I)) := by
    have h1 : (pcpTPDS I).toPushdownSystem.D.toTrace (u.map (pcpAB I) ++ v.map (pcpAB' I)) *
        (pcpTPDS I).toPushdownSystem.D.toTrace [pcpTop I] =
        x * (pcpTPDS I).toPushdownSystem.D.toTrace [pcpTop I] := by
      simpa [pcpPairTrace, DependenceAlphabet.toTrace_append, mul_assoc] using hx1
    exact ((pcpTPDS I).toPushdownSystem.D.trace_mul_right_cancel h1).symm
  subst hx
  rcases hcases with ⟨d, hd, hs1, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨hs1, rfl, b, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · left
    refine ⟨d, hd, hs1, rfl, ?_⟩
    rw [hx2, pcpPairTrace_append]
  · right; left
    refine ⟨rfl, rfl, ?_⟩
    simpa [pcpPairTrace, DependenceAlphabet.toTrace_append, mul_assoc] using hx2
  · right; right; left
    refine ⟨hs1, rfl, b, ?_⟩
    have h := pcpPairTrace_append I u v [b] [b]
    simpa [List.map_cons, List.map_nil, List.cons_append, List.nil_append] using hx2.trans h
  · right; right; right
    refine ⟨rfl, rfl, ?_⟩
    simpa [pcpPairTrace, DependenceAlphabet.toTrace_append, mul_assoc] using hx2

private theorem pcp_reach_from_init (I : List (Domino Bool))
    (c : (pcpTPDS I).toPushdownSystem.Conf)
    (hreach : (pcpTPDS I).toPushdownSystem.Reach (pcpSt0 I, pcpPairTrace I [] []) c) :
    (c.1 = pcpSt0 I ∧ c.2 = pcpPairTrace I [] []) ∨
    (c.1 = pcpSt1 I ∧ ∃ ds : List (Domino Bool), ds ≠ [] ∧ (∀ d ∈ ds, d ∈ I) ∧
      c.2 = pcpPairTrace I (tops ds) (bottoms ds)) ∨
    (c.1 = pcpSt2 I ∧ ∃ w : List Bool, w ≠ [] ∧ c.2 = pcpPairTrace I w w) ∨
    (c.1 = pcpSt3 I ∧
      ((∃ ds : List (Domino Bool), ds ≠ [] ∧ (∀ d ∈ ds, d ∈ I) ∧
          c.2 = pcpPairTrace I (tops ds) (bottoms ds)) ∨
       (∃ w : List Bool, w ≠ [] ∧ c.2 = pcpPairTrace I w w))) := by
  apply (pcpTPDS I).toPushdownSystem.reach_ind (h := hreach)
  · exact Or.inl ⟨rfl, rfl⟩
  · intro c₁ c₂ _ hstep ih
    rcases c₁ with ⟨s₁, t₁⟩
    rcases c₂ with ⟨s₂, t₂⟩
    simp only at ih ⊢
    rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, ds, hne, hmem, rfl⟩ | ⟨rfl, w, hne, rfl⟩ | ⟨rfl, _⟩
    · rcases pcp_step_from_pair I hstep with
        ⟨d, hd, _, rfl, rfl⟩ | ⟨h0, _, _⟩ | ⟨_, rfl, b, rfl⟩ | ⟨h0, _, _⟩
      · right; left
        refine ⟨rfl, [d], List.cons_ne_nil _ _, by simpa using hd, by simp [tops, bottoms]⟩
      · exact absurd (congrArg Fin.val h0) (by simp [pcpSt0, pcpSt1])
      · right; right; left
        exact ⟨rfl, [b], List.cons_ne_nil _ _, by simp⟩
      · exact absurd (congrArg Fin.val h0) (by simp [pcpSt0, pcpSt2])
    · rcases pcp_step_from_pair I hstep with
        ⟨d, hd, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · right; left
        refine ⟨rfl, ds ++ [d], by simp, fun x hx => ?_, ?_⟩
        · rcases List.mem_append.mp hx with hx | hx
          · exact hmem x hx
          · rw [List.mem_singleton.mp hx]; exact hd
        · simp [tops, bottoms]
      · right; right; right
        exact ⟨rfl, Or.inl ⟨ds, hne, hmem, rfl⟩⟩
      · rcases h1 with h1 | h1 <;>
          exact absurd (congrArg Fin.val h1) (by simp [pcpSt0, pcpSt1, pcpSt2])
      · exact absurd (congrArg Fin.val h1) (by simp [pcpSt1, pcpSt2])
    · rcases pcp_step_from_pair I hstep with
        ⟨_, _, h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨_, rfl, b, rfl⟩ | ⟨_, rfl, rfl⟩
      · rcases h2 with h2 | h2 <;>
          exact absurd (congrArg Fin.val h2) (by simp [pcpSt0, pcpSt1, pcpSt2])
      · exact absurd (congrArg Fin.val h2) (by simp [pcpSt1, pcpSt2])
      · right; right; left
        exact ⟨rfl, w ++ [b], by simp, rfl⟩
      · right; right; right
        exact ⟨rfl, Or.inr ⟨w, hne, rfl⟩⟩
    · rw [PushdownSystem.step_iff] at hstep
      obtain ⟨_, _, htr, _, _, _⟩ := hstep
      obtain ⟨_, hcases⟩ := (mem_transitions_pcpTPDS I).mp htr
      rcases hcases with ⟨_, _, h3 | h3, _, _⟩ | ⟨h3, _, _⟩ | ⟨h3 | h3, _, _⟩ | ⟨h3, _, _⟩ <;>
        exact absurd (congrArg Fin.val h3) (by simp [pcpSt0, pcpSt1, pcpSt2, pcpSt3])

private theorem pcp_reach_from_state1 (I : List (Domino Bool)) (u v : List Bool)
    (c : (pcpTPDS I).toPushdownSystem.Conf)
    (hreach : (pcpTPDS I).toPushdownSystem.Reach (pcpSt1 I, pcpPairTrace I u v) c) :
    (c.1 = pcpSt1 I ∨ c.1 = pcpSt3 I) ∧
      ∃ ds : List (Domino Bool), (∀ d ∈ ds, d ∈ I) ∧
        c.2 = pcpPairTrace I (u ++ tops ds) (v ++ bottoms ds) := by
  apply (pcpTPDS I).toPushdownSystem.reach_ind (h := hreach)
  · exact ⟨Or.inl rfl, [], fun _ h => False.elim (List.not_mem_nil h), by simp [tops, bottoms]⟩
  · intro c₁ c₂ _ hstep ih
    rcases c₁ with ⟨s₁, t₁⟩
    rcases c₂ with ⟨s₂, t₂⟩
    simp only at ih ⊢
    obtain ⟨hs₁, ds, hmem, rfl⟩ := ih
    rcases hs₁ with rfl | rfl
    · rcases pcp_step_from_pair I hstep with
        ⟨d, hd, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · refine ⟨Or.inl rfl, ds ++ [d], fun x hx => ?_, ?_⟩
        · rcases List.mem_append.mp hx with hx | hx
          · exact hmem x hx
          · rw [List.mem_singleton.mp hx]; exact hd
        · simp [tops, bottoms, List.append_assoc]
      · exact ⟨Or.inr rfl, ds, hmem, rfl⟩
      · rcases h1 with h1 | h1 <;>
          exact absurd (congrArg Fin.val h1) (by simp [pcpSt0, pcpSt1, pcpSt2])
      · exact absurd (congrArg Fin.val h1) (by simp [pcpSt1, pcpSt2])
    · rw [PushdownSystem.step_iff] at hstep
      obtain ⟨_, _, htr, _, _, _⟩ := hstep
      obtain ⟨_, hcases⟩ := (mem_transitions_pcpTPDS I).mp htr
      rcases hcases with ⟨_, _, h3 | h3, _, _⟩ | ⟨h3, _, _⟩ | ⟨h3 | h3, _, _⟩ | ⟨h3, _, _⟩ <;>
        exact absurd (congrArg Fin.val h3) (by simp [pcpSt0, pcpSt1, pcpSt2, pcpSt3])

private theorem pcp_reach_from_state2 (I : List (Domino Bool)) (w : List Bool)
    (c : (pcpTPDS I).toPushdownSystem.Conf)
    (hreach : (pcpTPDS I).toPushdownSystem.Reach (pcpSt2 I, pcpPairTrace I w w) c) :
    (c.1 = pcpSt2 I ∨ c.1 = pcpSt3 I) ∧
      ∃ w' : List Bool, c.2 = pcpPairTrace I (w ++ w') (w ++ w') := by
  apply (pcpTPDS I).toPushdownSystem.reach_ind (h := hreach)
  · exact ⟨Or.inl rfl, [], by simp⟩
  · intro c₁ c₂ _ hstep ih
    rcases c₁ with ⟨s₁, t₁⟩
    rcases c₂ with ⟨s₂, t₂⟩
    simp only at ih ⊢
    obtain ⟨hs₁, w', rfl⟩ := ih
    rcases hs₁ with rfl | rfl
    · rcases pcp_step_from_pair I hstep with
        ⟨_, _, h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨_, rfl, b, rfl⟩ | ⟨_, rfl, rfl⟩
      · rcases h2 with h2 | h2 <;>
          exact absurd (congrArg Fin.val h2) (by simp [pcpSt0, pcpSt1, pcpSt2])
      · exact absurd (congrArg Fin.val h2) (by simp [pcpSt1, pcpSt2])
      · exact ⟨Or.inl rfl, w' ++ [b], by simp [List.append_assoc]⟩
      · exact ⟨Or.inr rfl, w', rfl⟩
    · rw [PushdownSystem.step_iff] at hstep
      obtain ⟨_, _, htr, _, _, _⟩ := hstep
      obtain ⟨_, hcases⟩ := (mem_transitions_pcpTPDS I).mp htr
      rcases hcases with ⟨_, _, h3 | h3, _, _⟩ | ⟨h3, _, _⟩ | ⟨h3 | h3, _, _⟩ | ⟨h3, _, _⟩ <;>
        exact absurd (congrArg Fin.val h3) (by simp [pcpSt0, pcpSt1, pcpSt2, pcpSt3])

private theorem pcp_reach_state1_of_dominoes (I : List (Domino Bool)) (ds : List (Domino Bool))
    (hne : ds ≠ []) (hmem : ∀ d ∈ ds, d ∈ I) :
    (pcpTPDS I).toPushdownSystem.Reach (pcpSt0 I, pcpPairTrace I [] [])
      (pcpSt1 I, pcpPairTrace I (tops ds) (bottoms ds)) := by
  have hstep_append : ∀ (u v : List Bool) (es : List (Domino Bool)),
      (∀ d ∈ es, d ∈ I) →
      (pcpTPDS I).toPushdownSystem.Reach (pcpSt1 I, pcpPairTrace I u v)
        (pcpSt1 I, pcpPairTrace I (u ++ tops es) (v ++ bottoms es)) := by
    intro u v es
    induction es generalizing u v with
    | nil => intro _; simpa [tops, bottoms] using (pcpTPDS I).toPushdownSystem.reach_refl _
    | cons d rest ih =>
      intro hrest
      have hd : d ∈ I := hrest d List.mem_cons_self
      have hs : (pcpTPDS I).toPushdownSystem.Step (pcpSt1 I, pcpPairTrace I u v)
          (pcpSt1 I, pcpPairTrace I (u ++ d.top) (v ++ d.bottom)) := by
        rw [PushdownSystem.step_iff]
        refine ⟨pcpTop I, d.top.map (pcpAB I) ++ d.bottom.map (pcpAB' I) ++ [pcpTop I],
          (mem_transitions_pcpTPDS I).mpr ⟨rfl, Or.inl ⟨d, hd, Or.inr rfl, rfl, rfl⟩⟩,
          (pcpTPDS I).toPushdownSystem.D.toTrace (u.map (pcpAB I) ++ v.map (pcpAB' I)),
          by simp [pcpPairTrace, DependenceAlphabet.toTrace_append, mul_assoc],
          (pcpPairTrace_append I u v d.top d.bottom).symm⟩
      have htail := ih (u ++ d.top) (v ++ d.bottom)
        (fun x hx => hrest x (List.mem_cons_of_mem d hx))
      simpa [tops_cons, bottoms_cons, List.append_assoc] using
        (pcpTPDS I).toPushdownSystem.reach_trans
          ((pcpTPDS I).toPushdownSystem.reach_single hs) htail
  cases ds with
  | nil => exact absurd rfl hne
  | cons d rest =>
    have hd : d ∈ I := hmem d List.mem_cons_self
    have hfirst : (pcpTPDS I).toPushdownSystem.Step (pcpSt0 I, pcpPairTrace I [] [])
        (pcpSt1 I, pcpPairTrace I d.top d.bottom) := by
      rw [PushdownSystem.step_iff]
      refine ⟨pcpTop I, d.top.map (pcpAB I) ++ d.bottom.map (pcpAB' I) ++ [pcpTop I],
        (mem_transitions_pcpTPDS I).mpr ⟨rfl, Or.inl ⟨d, hd, Or.inl rfl, rfl, rfl⟩⟩,
        1, by simp [pcpPairTrace], by simp [pcpPairTrace]⟩
    have hrest := hstep_append d.top d.bottom rest (fun x hx => hmem x (List.mem_cons_of_mem d hx))
    simpa [tops_cons, bottoms_cons] using
      (pcpTPDS I).toPushdownSystem.reach_trans ((pcpTPDS I).toPushdownSystem.reach_single hfirst)
        hrest

private theorem pcp_reach_state2_of_word (I : List (Domino Bool)) (w : List Bool) (hne : w ≠ []) :
    (pcpTPDS I).toPushdownSystem.Reach (pcpSt0 I, pcpPairTrace I [] [])
      (pcpSt2 I, pcpPairTrace I w w) := by
  have hstep_append : ∀ (u v : List Bool),
      (pcpTPDS I).toPushdownSystem.Reach (pcpSt2 I, pcpPairTrace I u u)
        (pcpSt2 I, pcpPairTrace I (u ++ v) (u ++ v)) := by
    intro u v
    induction v generalizing u with
    | nil => simpa using (pcpTPDS I).toPushdownSystem.reach_refl _
    | cons b rest ih =>
      have hs : (pcpTPDS I).toPushdownSystem.Step (pcpSt2 I, pcpPairTrace I u u)
          (pcpSt2 I, pcpPairTrace I (u ++ [b]) (u ++ [b])) := by
        rw [PushdownSystem.step_iff]
        refine ⟨pcpTop I, [pcpAB I b, pcpAB' I b, pcpTop I],
          (mem_transitions_pcpTPDS I).mpr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, rfl, b, rfl⟩))⟩,
          (pcpTPDS I).toPushdownSystem.D.toTrace (u.map (pcpAB I) ++ u.map (pcpAB' I)),
          by simp [pcpPairTrace, DependenceAlphabet.toTrace_append, mul_assoc], ?_⟩
        simpa [List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
          (pcpPairTrace_append I u u [b] [b]).symm
      simpa [List.append_assoc] using
        (pcpTPDS I).toPushdownSystem.reach_trans ((pcpTPDS I).toPushdownSystem.reach_single hs)
          (ih (u ++ [b]))
  cases w with
  | nil => exact absurd rfl hne
  | cons b rest =>
    have hfirst : (pcpTPDS I).toPushdownSystem.Step (pcpSt0 I, pcpPairTrace I [] [])
        (pcpSt2 I, pcpPairTrace I [b] [b]) := by
      rw [PushdownSystem.step_iff]
      refine ⟨pcpTop I, [pcpAB I b, pcpAB' I b, pcpTop I],
        (mem_transitions_pcpTPDS I).mpr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, rfl, b, rfl⟩))⟩,
        1, by simp [pcpPairTrace], by simp [pcpPairTrace]⟩
    simpa using
      (pcpTPDS I).toPushdownSystem.reach_trans ((pcpTPDS I).toPushdownSystem.reach_single hfirst)
        (hstep_append [b] rest)

private theorem pcp_step_1_to_3 (I : List (Domino Bool)) (u v : List Bool) :
    (pcpTPDS I).toPushdownSystem.Step (pcpSt1 I, pcpPairTrace I u v)
      (pcpSt3 I, pcpPairTrace I u v) := by
  rw [PushdownSystem.step_iff]
  exact ⟨pcpTop I, [pcpTop I],
    (mem_transitions_pcpTPDS I).mpr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩,
    (pcpTPDS I).toPushdownSystem.D.toTrace (u.map (pcpAB I) ++ v.map (pcpAB' I)),
    by simp [pcpPairTrace, DependenceAlphabet.toTrace_append, mul_assoc],
    by simp [pcpPairTrace, DependenceAlphabet.toTrace_append, mul_assoc]⟩

private theorem pcp_step_2_to_3 (I : List (Domino Bool)) (w : List Bool) :
    (pcpTPDS I).toPushdownSystem.Step (pcpSt2 I, pcpPairTrace I w w)
      (pcpSt3 I, pcpPairTrace I w w) := by
  rw [PushdownSystem.step_iff]
  exact ⟨pcpTop I, [pcpTop I],
    (mem_transitions_pcpTPDS I).mpr ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩,
    (pcpTPDS I).toPushdownSystem.D.toTrace (w.map (pcpAB I) ++ w.map (pcpAB' I)),
    by simp [pcpPairTrace, DependenceAlphabet.toTrace_append, mul_assoc],
    by simp [pcpPairTrace, DependenceAlphabet.toTrace_append, mul_assoc]⟩

/-! ### Exact Characterization of `pcpConfSentence`, Counterexample, Repair, and Undecidability -/

theorem pcpConfSentence_valid (I : List (Domino Bool)) :
    pcpConfSentence.Valid (pcpTPDS I).numStates (pcpTPDS I).numAlpha none 0 := by
  change pcpConfSentence.Valid 4 5 none 0
  decide

/-- Exact semantic characterization of `pcpConfSentence` in `ConfGraph(pcpTPDS I)`:
it holds if and only if `I` has a nonempty domino sequence with equal *nonempty* top and bottom
words (`main.tex` lines 425–473). -/
theorem pcpConfSentence_realize_iff (I : List (Domino Bool)) :
    ((pcpTPDS I).toPushdownSystem.Conf ⊨
      pcpConfSentence.toBoundedFormula (pcpTPDS I) (pcpConfSentence_valid I)) ↔
      ∃ ds : List (Domino Bool), ds ≠ [] ∧ (∀ d ∈ ds, d ∈ I) ∧
        tops ds = bottoms ds ∧ tops ds ≠ [] := by
  rw [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
  have hdef : (default : Empty → (pcpTPDS I).toPushdownSystem.Conf) = Empty.elim :=
    funext fun e => Empty.elim e
  have hfin0 : (default : Fin 0 → (pcpTPDS I).toPushdownSystem.Conf) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [hdef, hfin0, ConfFOFormula.realize_toBoundedFormula]
  have hreal :
      pcpConfSentence.Realize (pcpTPDS I) none (fun _ => False) (pcpConfSentence_valid I)
        Fin.elim0 ↔
        ∃ c₁ c₂ c₃ : (pcpTPDS I).toPushdownSystem.Conf,
          c₁.1 = pcpSt1 I ∧ c₂.1 = pcpSt2 I ∧ c₃.1 = pcpSt3 I ∧
          (pcpTPDS I).toPushdownSystem.Reach (pcpSt0 I, pcpPairTrace I [] []) c₁ ∧
          (pcpTPDS I).toPushdownSystem.Reach c₁ c₃ ∧
          (pcpTPDS I).toPushdownSystem.Reach (pcpSt0 I, pcpPairTrace I [] []) c₂ ∧
          (pcpTPDS I).toPushdownSystem.Reach c₂ c₃ := by
    simp only [pcpConfSentence, ConfFOFormula.realize_ex, ConfFOFormula.realize_and]
    refine exists_congr fun c₁ => exists_congr fun c₂ => exists_congr fun c₃ => ?_
    simp only [ConfFOFormula.realize_state, ConfFOFormula.realize_reach,
      ConfFOTerm.realize_toLanguageTerm_var, ConfFOTerm.realize_toLanguageTerm_const,
      pcpPairTrace, List.map_nil, List.nil_append, pcpSt0, pcpSt1, pcpSt2, pcpSt3, pcpTop]
    rfl
  rw [hreal]
  constructor
  · rintro ⟨⟨s₁, t₁⟩, ⟨s₂, t₂⟩, c₃, hc1, hc2, hc3, h01, h13, h02, h23⟩
    simp only at hc1 hc2
    subst hc1; subst hc2
    have h1 := pcp_reach_from_init I (pcpSt1 I, t₁) h01
    rcases h1 with ⟨h, _⟩ | ⟨_, ds₁, hne1, hmem1, ht1⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd (congrArg Fin.val h) (by simp [pcpSt0, pcpSt1])
    · simp only at ht1; subst ht1
      have h13' := pcp_reach_from_state1 I (tops ds₁) (bottoms ds₁) c₃ h13
      obtain ⟨_, ds₂, hmem2, ht3_1⟩ := h13'
      have h2 := pcp_reach_from_init I (pcpSt2 I, t₂) h02
      rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, w₁, hne2, ht2⟩ | ⟨h, _⟩
      · exact absurd (congrArg Fin.val h) (by simp [pcpSt0, pcpSt2])
      · exact absurd (congrArg Fin.val h) (by simp [pcpSt1, pcpSt2])
      · simp only at ht2; subst ht2
        have h23' := pcp_reach_from_state2 I w₁ c₃ h23
        obtain ⟨_, w₂, ht3_2⟩ := h23'
        have heq := (pcp_trace_pair_eq_iff I _ _ _ _).mp (ht3_1.symm.trans ht3_2)
        refine ⟨ds₁ ++ ds₂, by simp [hne1], fun d hd => ?_, ?_, ?_⟩
        · rcases List.mem_append.mp hd with hd | hd
          · exact hmem1 d hd
          · exact hmem2 d hd
        · simp [tops_append, bottoms_append, heq.1, heq.2]
        · rw [tops_append, heq.1]
          simp [hne2]
      · exact absurd (congrArg Fin.val h) (by simp [pcpSt2, pcpSt3])
    · exact absurd (congrArg Fin.val h) (by simp [pcpSt1, pcpSt2])
    · exact absurd (congrArg Fin.val h) (by simp [pcpSt1, pcpSt3])
  · rintro ⟨ds, hne, hmem, heq, htop_ne⟩
    let w := tops ds
    refine ⟨(pcpSt1 I, pcpPairTrace I w w), (pcpSt2 I, pcpPairTrace I w w),
      (pcpSt3 I, pcpPairTrace I w w),
      rfl, rfl, rfl, ?_, (pcpTPDS I).toPushdownSystem.reach_single (pcp_step_1_to_3 I w w),
      pcp_reach_state2_of_word I w htop_ne,
      (pcpTPDS I).toPushdownSystem.reach_single (pcp_step_2_to_3 I w)⟩
    have h := pcp_reach_state1_of_dominoes I ds hne hmem
    simpa [w, heq] using h

/-- **Boundary-slip counterexample witness (`main.tex` lines 403–473)**: for the PCP instance
`I₀ = [⟨[], []⟩]` consisting of the empty domino `(ε, ε)`, `I₀` is `Solvable`, yet
`ConfGraph(pcpTPDS I₀)` does *not* satisfy `pcpConfSentence` (because every path through state `q`
writes at least one letter from `{a, b}`). -/
theorem example_undecidable_empty_domino_counterexample :
    let I₀ : List (Domino Bool) := [⟨[], []⟩]
    Solvable I₀ ∧
      ¬ ((pcpTPDS I₀).toPushdownSystem.Conf ⊨
        pcpConfSentence.toBoundedFormula (pcpTPDS I₀) (pcpConfSentence_valid I₀)) := by
  intro I₀
  constructor
  · exact ⟨I₀, List.cons_ne_nil _ _, fun _ h => h, rfl⟩
  · rw [pcpConfSentence_realize_iff]
    rintro ⟨ds, _, hmem, _, htop_ne⟩
    have hnil : ∀ es : List (Domino Bool), (∀ d ∈ es, d ∈ I₀) → tops es = [] := by
      intro es
      induction es with
      | nil => intro _; rfl
      | cons d rest ih =>
        intro hes
        have hd : d = ⟨[], []⟩ := by simpa [I₀] using hes d List.mem_cons_self
        rw [tops_cons, hd, List.nil_append]
        exact ih (fun x hx => hes x (List.mem_cons_of_mem d hx))
    exact htop_ne (hnil ds hmem)

/-- **Sharp repaired equivalence for Example `E-undecidable` (`main.tex` lines 425–473)**: a binary
PCP instance `I` is solvable iff it either contains the empty domino `(ε, ε)` or satisfies
`pcpConfSentence` in `ConfGraph(pcpTPDS I)`. -/
theorem solvable_iff_emptyDomino_or_pcpConfSentence (I : List (Domino Bool)) :
    Solvable I ↔
      (∃ d ∈ I, d.top = [] ∧ d.bottom = []) ∨
        ((pcpTPDS I).toPushdownSystem.Conf ⊨
          pcpConfSentence.toBoundedFormula (pcpTPDS I) (pcpConfSentence_valid I)) := by
  rw [pcpConfSentence_realize_iff]
  constructor
  · rintro ⟨ds, hne, hmem, heq⟩
    by_cases htop : tops ds = []
    · left
      cases ds with
      | nil => exact absurd rfl hne
      | cons d rest =>
        have htop_d : d.top = [] := (List.append_eq_nil_iff.mp (by simpa [tops_cons] using htop)).1
        have hbot : bottoms (d :: rest) = [] := heq.symm.trans htop
        have hbot_d : d.bottom = [] :=
          (List.append_eq_nil_iff.mp (by simpa [bottoms_cons] using hbot)).1
        exact ⟨d, hmem d List.mem_cons_self, htop_d, hbot_d⟩
    · exact Or.inr ⟨ds, hne, hmem, heq, htop⟩
  · rintro (⟨d, hd, ht, hb⟩ | ⟨ds, hne, hmem, heq, _⟩)
    · exact ⟨[d], List.cons_ne_nil _ _, by simpa using hd, by simp [tops, bottoms, ht, hb]⟩
    · exact ⟨ds, hne, hmem, heq⟩

/-- **Example `E-undecidable` (`main.tex` lines 390–474)**: the first-order theory of `ConfGraph(𝒫)`
is not uniformly decidable over the class of all trace-pushdown systems. -/
theorem example_undecidable_confFOTheory_uniform :
    ¬ ∃ dec : FinTPDS × ConfFOFormula → Bool,
      Computable dec ∧
      ∀ (P : FinTPDS), P.IsTPDS →
        ∀ (φ : ConfFOFormula) (hφ : φ.Valid P.numStates P.numAlpha none 0),
          dec (P, φ) = true ↔
            (P.toPushdownSystem.Conf ⊨ φ.toBoundedFormula P hφ) := by
  rintro ⟨dec, hcomp, hspec⟩
  apply not_computablePred_solvable_bool
  let hasEmpty : List (Domino Bool) → Bool :=
    fun I => I.any fun d => decide (d.top = [] ∧ d.bottom = [])
  have hEmpty_prim : Primrec hasEmpty := by
    refine Primrec.list_any Primrec.id ?_
    unfold Primrec₂
    exact Primrec.and.comp
      (Primrec.eq.decide.comp (Domino.primrec_top.comp Primrec.snd) (Primrec.const []))
      (Primrec.eq.decide.comp (Domino.primrec_bottom.comp Primrec.snd) (Primrec.const [])) |>.of_eq
        fun p => by simp
  let red : List (Domino Bool) → Bool :=
    fun I => hasEmpty I || dec (pcpTPDS I, pcpConfSentence)
  have hred_comp : Computable red :=
    Primrec.or.to_comp.comp hEmpty_prim.to_comp
      (hcomp.comp (primrec_pcpTPDS.to_comp.pair (Computable.const pcpConfSentence)))
  have hpred : ComputablePred (fun I : List (Domino Bool) => red I = true) :=
    ⟨inferInstance, hred_comp.of_eq fun _ => by simp⟩
  refine hpred.of_eq fun I => ?_
  rw [solvable_iff_emptyDomino_or_pcpConfSentence]
  have hspecI := hspec (pcpTPDS I) (isTPDS_pcpTPDS I) pcpConfSentence (pcpConfSentence_valid I)
  simp only [red, hasEmpty, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, hspecI]

/-- **Example `E-undecidable` for `𝒮(𝒫)` (`main.tex` lines 390–474 & `L-reduction`)**: the
first-order theory of `𝒮(𝒫)` is likewise not uniformly decidable over all trace-pushdown systems. -/
theorem example_undecidable_traceFOTheory_uniform :
    ¬ ∃ dec : FinTPDS × TraceFOFormula → Bool,
      Computable dec ∧
      ∀ (P : FinTPDS), P.IsTPDS →
        ∀ (φ : TraceFOFormula) (hφ : φ.Valid P.numStates P.numAlpha [] 0),
          dec (P, φ) = true ↔
            (P.toPushdownSystem.D.TraceMonoid ⊨ φ.toBoundedFormula P hφ) := by
  rintro ⟨dec, hcomp, hspec⟩
  apply not_computablePred_solvable_bool
  let hasEmpty : List (Domino Bool) → Bool :=
    fun I => I.any fun d => decide (d.top = [] ∧ d.bottom = [])
  have hEmpty_prim : Primrec hasEmpty := by
    refine Primrec.list_any Primrec.id ?_
    unfold Primrec₂
    exact Primrec.and.comp
      (Primrec.eq.decide.comp (Domino.primrec_top.comp Primrec.snd) (Primrec.const []))
      (Primrec.eq.decide.comp (Domino.primrec_bottom.comp Primrec.snd) (Primrec.const [])) |>.of_eq
        fun p => by simp
  let red : List (Domino Bool) → Bool :=
    fun I => hasEmpty I || dec (pcpTPDS I, pcpTraceSentence)
  have hred_comp : Computable red :=
    Primrec.or.to_comp.comp hEmpty_prim.to_comp
      (hcomp.comp (primrec_pcpTPDS.to_comp.pair (Computable.const pcpTraceSentence)))
  have hpred : ComputablePred (fun I : List (Domino Bool) => red I = true) :=
    ⟨inferInstance, hred_comp.of_eq fun _ => by simp⟩
  refine hpred.of_eq fun I => ?_
  rw [solvable_iff_emptyDomino_or_pcpConfSentence]
  have hvalidTr : pcpTraceSentence.Valid (pcpTPDS I).numStates (pcpTPDS I).numAlpha [] 0 :=
    valid_translateConfFOFormula (NQ := 4) (S := 5) .none
      (fun _ h => False.elim (List.not_mem_nil h)) (pcpConfSentence_valid I)
  have hspecI := hspec (pcpTPDS I) (isTPDS_pcpTPDS I) pcpTraceSentence hvalidTr
  have hbridge :
      ((pcpTPDS I).toPushdownSystem.D.TraceMonoid ⊨
        pcpTraceSentence.toBoundedFormula (pcpTPDS I) hvalidTr) ↔
      ((pcpTPDS I).toPushdownSystem.Conf ⊨
        pcpConfSentence.toBoundedFormula (pcpTPDS I) (pcpConfSentence_valid I)) := by
    rw [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
    have hdef1 : (default : Empty → (pcpTPDS I).toPushdownSystem.D.TraceMonoid) = Empty.elim :=
      funext fun e => Empty.elim e
    have hdef2 : (default : Empty → (pcpTPDS I).toPushdownSystem.Conf) = Empty.elim :=
      funext fun e => Empty.elim e
    have hfin1 : (default : Fin 0 → (pcpTPDS I).toPushdownSystem.D.TraceMonoid) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    have hfin2 : (default : Fin 0 → (pcpTPDS I).toPushdownSystem.Conf) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [hdef1, hdef2, hfin1, hfin2,
      TraceFOFormula.realize_toBoundedFormula, ConfFOFormula.realize_toBoundedFormula]
    have htr := realize_translateConfFOFormula (pcpTPDS I) .none (fun _ => False) (fun _ _ => False)
      trivial (φ := pcpConfSentence) (qs := []) (fun _ h => False.elim (List.not_mem_nil h))
      (pcpConfSentence_valid I) Fin.elim0
    refine htr.symm.trans ?_
    have hfn : (fun i : Fin ([] : List ℕ).length =>
        ((⟨([][i.val]'i.isLt), False.elim (List.not_mem_nil (List.getElem_mem i.isLt))⟩ :
            Fin (pcpTPDS I).numStates),
          (Fin.elim0 : Fin 0 → (pcpTPDS I).toPushdownSystem.D.TraceMonoid) i)) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    exact iff_of_eq (congrArg
      (pcpConfSentence.Realize (pcpTPDS I) none (fun _ => False) (pcpConfSentence_valid I)) hfn)
  simp only [red, hasEmpty, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, hspecI, hbridge]

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- A concrete non-degenerate 2-state, 3-letter loop-connected tPDS with non-trivial concurrency
(`0 ∥ 1`, both dependent on `2`) and nontrivial transitions. -/
@[expose] def nonvacuityLoopConnectedTPDS : FinTPDS :=
  ⟨2, 3, [(0, 2), (1, 2)], [(0, 2, [0, 2], 1), (1, 2, [1, 2], 1), (0, 2, [0, 1, 2], 1)]⟩

/-- Unconditional non-degenerate joint-hypothesis witness demonstrating non-vacuity of
`IsLoopConnectedTPDS`, `IsSaturated`, and the main theorems `T-reachability-fnf-automatic`,
`T-semi-main`, and `T-main`. -/
theorem nonvacuity_loopConnectedTPDS_witness :
    ∃ (P : FinTPDS) (hQ : P.numStates = 2) (hA : P.numAlpha = 3),
      P.toDependenceAlphabet.indep ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      P.toDependenceAlphabet.rel ⟨0, by omega⟩ ⟨2, by omega⟩ ∧
      P.IsLoopConnectedTPDS ∧
      P.toPushdownSystem.IsSaturated ∧
      P.toPushdownSystem.Reach
        (⟨0, by omega⟩, P.toDependenceAlphabet.toTrace [⟨2, by omega⟩])
        (⟨1, by omega⟩,
          P.toDependenceAlphabet.toTrace [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]) := by
  let P := nonvacuityLoopConnectedTPDS
  have hrel2 : ∀ c : Fin P.numAlpha, P.toDependenceAlphabet.rel ⟨2, by decide⟩ c := by
    intro c
    have hall : ∀ x : Fin 3, nonvacuityLoopConnectedTPDS.depBool 2 x.val = true := by decide
    exact hall ⟨c.val, c.isLt⟩
  have htr_mem : ∀ p q : Fin P.numStates, ∀ a : Fin P.numAlpha, ∀ w : List (Fin P.numAlpha),
      (p, a, w, q) ∈ P.toPushdownSystem.transitions ↔
        a = ⟨2, by decide⟩ ∧
          ((p = ⟨0, by decide⟩ ∧ q = ⟨1, by decide⟩ ∧ w = [⟨0, by decide⟩, ⟨2, by decide⟩]) ∨
           (p = ⟨1, by decide⟩ ∧ q = ⟨1, by decide⟩ ∧ w = [⟨1, by decide⟩, ⟨2, by decide⟩]) ∨
           (p = ⟨0, by decide⟩ ∧ q = ⟨1, by decide⟩ ∧
              w = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩])) := by
    intro p q a w
    rw [FinTPDS.mem_transitions_toPushdownSystem]
    simp only [P, nonvacuityLoopConnectedTPDS, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq]
    have hmap : ∀ u v : List (Fin P.numAlpha), u.map Fin.val = v.map Fin.val ↔ u = v := fun u v =>
      ⟨fun h => List.map_injective_iff.mpr Fin.val_injective h, fun h => congrArg _ h⟩
    constructor
    · rintro (⟨hp, ha, hw, hq⟩ | ⟨hp, ha, hw, hq⟩ | ⟨hp, ha, hw, hq⟩)
      · exact ⟨Fin.ext ha, Or.inl ⟨Fin.ext hp, Fin.ext hq, (hmap _ _).mp hw⟩⟩
      · exact ⟨Fin.ext ha, Or.inr (Or.inl ⟨Fin.ext hp, Fin.ext hq, (hmap _ _).mp hw⟩)⟩
      · exact ⟨Fin.ext ha, Or.inr (Or.inr ⟨Fin.ext hp, Fin.ext hq, (hmap _ _).mp hw⟩)⟩
    · rintro ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
      · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  have htpds : P.toPushdownSystem.IsTPDS :=
    { dep_subset := by
        intro p a w q htr c _
        obtain ⟨rfl, _⟩ := (htr_mem p q a w).mp htr
        exact (DependenceAlphabet.mem_depOf _).mpr (hrel2 c)
      commute := by
        intro p a v q b w r h1 h2 hind
        obtain ⟨rfl, _⟩ := (htr_mem _ _ _ _).mp h1
        obtain ⟨rfl, _⟩ := (htr_mem _ _ _ _).mp h2
        exact False.elim (hind.not_rel (DependenceAlphabet.refl _ _)) }
  have hsat : P.toPushdownSystem.IsSaturated := by
    rw [PushdownSystem.isSaturated_iff]
    intro p q r a b u v _ h2 _
    obtain ⟨_, ⟨_, _, hw⟩ | ⟨_, _, hw⟩ | ⟨_, _, hw⟩⟩ := (htr_mem _ _ _ _).mp h2 <;> simp at hw
  have hloop : P.toPushdownSystem.IsLoopConnected := by
    rw [PushdownSystem.isLoopConnected_iff]
    refine ⟨hsat, fun n p a u v hp ha hsteps => ?_⟩
    cases n with
    | zero =>
      simp only [List.ofFn_zero, List.flatten_nil]
      have hemp : DependenceAlphabet.wordAlph ([] : List (Fin P.numAlpha)) = ∅ := by
        ext x; simp [DependenceAlphabet.mem_wordAlph]
      change P.toDependenceAlphabet.IsConnected (DependenceAlphabet.wordAlph [])
      rw [hemp]
      exact DependenceAlphabet.isConnected_empty _
    | succ m =>
      have hp1 : ∀ i : Fin (m + 1), p i.succ = ⟨1, by decide⟩ := by
        intro i
        obtain ⟨_, ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩⟩ := (htr_mem _ _ _ _).mp (hsteps i).1 <;>
          exact hq
      have hp0 : p 0 = ⟨1, by decide⟩ := hp.trans (hp1 (Fin.last m))
      have hu1 : ∀ i : Fin (m + 1), u i = [⟨1, by decide⟩] := by
        intro i
        have hpi : p i.castSucc = ⟨1, by decide⟩ := by
          cases i using Fin.cases with
          | zero => exact hp0
          | succ j => exact hp1 j.castSucc
        obtain ⟨htr, hind⟩ := hsteps i
        obtain ⟨_, ⟨hp', _, _⟩ | ⟨_, _, hw⟩ | ⟨hp', _, _⟩⟩ := (htr_mem _ _ _ _).mp htr
        · exact absurd (congrArg Fin.val (hpi.symm.trans hp')) (by decide)
        · have hlen : (u i ++ a i.succ :: v i).length = 2 := by rw [hw]; rfl
          cases hvi : v i with
          | nil =>
            rw [hvi] at hw hlen
            cases hui : u i with
            | nil =>
              rw [hui] at hlen
              simp only [List.nil_append, List.length_cons, List.length_nil] at hlen
              omega
            | cons x xs =>
              rw [hui] at hw hlen
              cases xs with
              | nil =>
                simp only [List.cons_append, List.nil_append] at hw
                injection hw with hx _
                exact congrArg (· :: []) hx
              | cons _ _ =>
                simp only [List.length_append, List.length_cons, List.length_nil] at hlen
                omega
          | cons c cs =>
            rw [hvi] at hw hlen
            cases hui : u i with
            | nil =>
              rw [hui] at hw hlen
              cases cs with
              | nil =>
                simp only [List.nil_append] at hw
                injection hw with _ h2
                injection h2 with hc _
                have hc_mem : c ∈ v i := by rw [hvi]; exact List.mem_cons_self
                exact False.elim ((hind c hc_mem).not_rel
                  (hc ▸ DependenceAlphabet.symm _ (hrel2 _)))
              | cons _ _ =>
                simp only [List.nil_append, List.length_cons] at hlen
                omega
            | cons _ _ =>
              rw [hui] at hlen
              simp only [List.length_append, List.length_cons] at hlen
              omega
        · exact absurd (congrArg Fin.val (hpi.symm.trans hp')) (by decide)
      have hset : DependenceAlphabet.wordAlph (List.ofFn u).flatten = {⟨1, by decide⟩} := by
        ext x
        rw [DependenceAlphabet.mem_wordAlph, List.mem_flatten]
        constructor
        · rintro ⟨l, hl, hxl⟩
          rw [List.mem_ofFn] at hl
          obtain ⟨i, rfl⟩ := hl
          rw [hu1 i] at hxl
          simpa using hxl
        · intro hx
          have hx1 : x = ⟨1, by decide⟩ := Set.mem_singleton_iff.mp hx
          subst hx1
          exact ⟨u 0, List.mem_ofFn.mpr ⟨0, rfl⟩, by rw [hu1 0]; exact List.mem_cons_self⟩
      change P.toDependenceAlphabet.IsConnected (DependenceAlphabet.wordAlph (List.ofFn u).flatten)
      rw [hset]
      exact DependenceAlphabet.isConnected_singleton _ (⟨1, by decide⟩ : Fin P.numAlpha)
  have hreach : P.toPushdownSystem.Reach
      (⟨0, by decide⟩, P.toDependenceAlphabet.toTrace [⟨2, by decide⟩])
      (⟨1, by decide⟩,
        P.toDependenceAlphabet.toTrace [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]) := by
    apply P.toPushdownSystem.reach_single
    change P.toPushdownSystem.Step
      (⟨0, by decide⟩, P.toPushdownSystem.D.toTrace [⟨2, by decide⟩])
      (⟨1, by decide⟩,
        P.toPushdownSystem.D.toTrace [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩])
    rw [PushdownSystem.step_iff]
    exact ⟨⟨2, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩],
      (htr_mem _ _ _ _).mpr ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩, 1, by simp, by simp⟩
  refine ⟨P, rfl, rfl, ?_, ?_, (FinTPDS.isLoopConnectedTPDS_iff P).mpr ⟨htpds, hloop⟩, hsat, hreach⟩
  · rw [DependenceAlphabet.indep_iff_not_rel]
    change ¬ (P.depBool 0 1 = true)
    decide
  · change P.depBool 0 2 = true
    decide

end Papers.arxiv_2507_15733
