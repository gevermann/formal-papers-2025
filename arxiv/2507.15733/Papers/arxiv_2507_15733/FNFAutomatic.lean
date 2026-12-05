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

public import Papers.arxiv_2507_15733.FoataNormalForm
public import Papers.arxiv_2507_15733.FinNFA
public import Papers.arxiv_2507_15733.FNFAutomaticOps
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# FNF-Automatic Relations and Effective Boolean, Projection, and Composition Closures

This module formalizes Definition `D-fnf-automatic` and the effective closure properties of
fnf-automatic relations from Section 3 of Dietrich Kuske, *The theory of reachability in
trace-pushdown systems* (`arXiv:2507.15733`, `main.tex`,
lines 900–1007):

* Base-`M` tuple encodings bridging abstract finite `DependenceAlphabet`s to computable `FinNFA`s.
* Relation languages `relLang` (`L_ℜ ⊆ (𝔉^k)*`) and `IsFNFAutomatic` (`Definition D-fnf-automatic`).
* The concrete example `ℜ = {([A][A], [B])}` (`main.tex` lines 938–950).
* Effective `FinNFA` constructions and regularity closures for `eFNF`, `Id_𝕄`, union, intersection,
  complement, coordinate reindexing / inversion, existential projection, and relational composition
  (`main.tex` lines 961–1007).
-/

public section

namespace Papers.arxiv_2507_15733

universe u

/-! ### Relation Languages and `IsFNFAutomatic` (`Definition D-fnf-automatic`) -/

namespace DependenceAlphabet

variable {α : Type u} (D : DependenceAlphabet α)

/-- The language `L_ℜ ⊆ (𝔉^k)*` of a `k`-ary trace relation `ℜ ⊆ 𝕄^k` (`main.tex`
lines 902–936): a word `W` over `Fin k → IndepSet D` belongs to `L_ℜ` iff each track `W_i` is
in extended Foata normal form and `([W_1], ..., [W_k]) ∈ ℜ`. -/
def relLang {k : ℕ} (R : Set (Fin k → D.TraceMonoid)) : Language (Fin k → IndepSet D) :=
  {W | (∀ i : Fin k, D.IsEFNF (W.map (fun v => v i))) ∧
    (fun i : Fin k => D.evalFNF (W.map (fun v => v i))) ∈ R}

/-- Membership characterization for `relLang`. -/
theorem mem_relLang {k : ℕ} {R : Set (Fin k → D.TraceMonoid)}
    {W : List (Fin k → IndepSet D)} :
    W ∈ D.relLang R ↔
      (∀ i : Fin k, D.IsEFNF (W.map (fun v => v i))) ∧
      (fun i : Fin k => D.evalFNF (W.map (fun v => v i))) ∈ R := by rfl

/-- Definition `D-fnf-automatic` (`main.tex` lines 952–955): a `k`-ary trace relation `ℜ ⊆ 𝕄^k`
is *fnf-automatic* iff `L_ℜ ⊆ (𝔉^k)*` is regular. -/
def IsFNFAutomatic {k : ℕ} (R : Set (Fin k → D.TraceMonoid)) : Prop :=
  (D.relLang R).IsRegular

/-- Characterization of `IsFNFAutomatic`. -/
theorem isFNFAutomatic_iff {k : ℕ} {R : Set (Fin k → D.TraceMonoid)} :
    D.IsFNFAutomatic R ↔ (D.relLang R).IsRegular := by rfl

/-- View a unary trace language `L ⊆ 𝕄` as a `1`-ary relation on `𝕄`. -/
def unaryRel (L : Set D.TraceMonoid) : Set (Fin 1 → D.TraceMonoid) :=
  {v | v 0 ∈ L}

/-- Membership in `unaryRel`. -/
theorem mem_unaryRel {L : Set D.TraceMonoid} {v : Fin 1 → D.TraceMonoid} :
    v ∈ D.unaryRel L ↔ v 0 ∈ L := by rfl

/-- View a binary trace relation `R ⊆ 𝕄 × 𝕄` as a `2`-ary relation on `𝕄`. -/
def binaryRel (R : Set (D.TraceMonoid × D.TraceMonoid)) : Set (Fin 2 → D.TraceMonoid) :=
  {v | (v 0, v 1) ∈ R}

/-- Membership in `binaryRel`. -/
theorem mem_binaryRel {R : Set (D.TraceMonoid × D.TraceMonoid)} {v : Fin 2 → D.TraceMonoid} :
    v ∈ D.binaryRel R ↔ (v 0, v 1) ∈ R := by rfl

/-- Unary relation language `L_𝔏 ⊆ 𝔉*`. -/
def relLang₁ (L : Set D.TraceMonoid) : Language (IndepSet D) :=
  {W | D.IsEFNF W ∧ D.evalFNF W ∈ L}

/-- Binary relation language `L_ℜ ⊆ (𝔉 × 𝔉)*`. -/
def relLang₂ (R : Set (D.TraceMonoid × D.TraceMonoid)) : Language (IndepSet D × IndepSet D) :=
  {W | D.IsEFNF (W.map Prod.fst) ∧ D.IsEFNF (W.map Prod.snd) ∧
    (D.evalFNF (W.map Prod.fst), D.evalFNF (W.map Prod.snd)) ∈ R}

theorem mem_relLang₁ {L : Set D.TraceMonoid} {W : List (IndepSet D)} :
    W ∈ D.relLang₁ L ↔ D.IsEFNF W ∧ D.evalFNF W ∈ L := by rfl

theorem mem_relLang₂ {R : Set (D.TraceMonoid × D.TraceMonoid)}
    {W : List (IndepSet D × IndepSet D)} :
    W ∈ D.relLang₂ R ↔ D.IsEFNF (W.map Prod.fst) ∧ D.IsEFNF (W.map Prod.snd) ∧
      (D.evalFNF (W.map Prod.fst), D.evalFNF (W.map Prod.snd)) ∈ R := by rfl

/-- Evaluating `W ++ ∅^m` equals evaluating `W`. -/
theorem evalFNF_append_replicate_empty (W : List (IndepSet D)) (m : ℕ) :
    D.evalFNF (W ++ List.replicate m (IndepSet.empty D)) = D.evalFNF W := by
  have hrep : ∀ k, D.evalFNF (List.replicate k (IndepSet.empty D)) = 1 := by
    intro k
    induction k with
    | zero => exact D.evalFNF_nil
    | succ k ih => rw [List.replicate_succ, D.evalFNF_cons, IndepSet.toTrace_empty, one_mul, ih]
  rw [D.evalFNF_append, hrep, mul_one]

/-- `IsFNFAutomatic` for unary relations matches regularity of `relLang₁`. -/
theorem isFNFAutomatic_unaryRel_iff {L : Set D.TraceMonoid} :
    D.IsFNFAutomatic (D.unaryRel L) ↔ (D.relLang₁ L).IsRegular := by
  constructor
  · rintro ⟨σ, hfin, M, hM⟩
    refine ⟨σ, hfin, M.comap (fun A _ => A), ?_⟩
    ext W
    rw [DFA.accepts_comap]
    change W.map (fun A (_ : Fin 1) => A) ∈ M.accepts ↔ W ∈ D.relLang₁ L
    rw [hM, mem_relLang, mem_relLang₁]
    simp only [unaryRel, Set.mem_ofPred_eq, List.map_map, Function.comp_def, List.map_id']
    exact ⟨fun ⟨h, hm⟩ => ⟨h 0, hm⟩, fun ⟨h, hm⟩ => ⟨fun _ => h, hm⟩⟩
  · rintro ⟨σ, hfin, M, hM⟩
    refine ⟨σ, hfin, M.comap (fun v => v 0), ?_⟩
    ext W
    rw [DFA.accepts_comap]
    change W.map (fun v => v 0) ∈ M.accepts ↔ W ∈ D.relLang (D.unaryRel L)
    rw [hM, mem_relLang, mem_relLang₁]
    simp only [unaryRel, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, hmem⟩
      exact ⟨fun i => by fin_cases i; exact h, hmem⟩
    · rintro ⟨h, hmem⟩
      exact ⟨h 0, hmem⟩

/-- `IsFNFAutomatic` for binary relations matches regularity of `relLang₂`. -/
theorem isFNFAutomatic_binaryRel_iff {R : Set (D.TraceMonoid × D.TraceMonoid)} :
    D.IsFNFAutomatic (D.binaryRel R) ↔ (D.relLang₂ R).IsRegular := by
  constructor
  · rintro ⟨σ, hfin, M, hM⟩
    refine ⟨σ, hfin, M.comap (fun p i => if i = 0 then p.1 else p.2), ?_⟩
    ext W
    rw [DFA.accepts_comap]
    change W.map (fun p (i : Fin 2) => if i = 0 then p.1 else p.2) ∈ M.accepts ↔ W ∈ D.relLang₂ R
    rw [hM, mem_relLang, mem_relLang₂]
    simp only [binaryRel, Set.mem_ofPred_eq, List.map_map, Function.comp_def]
    constructor
    · rintro ⟨h, hmem⟩
      exact ⟨by simpa using h 0, by simpa using h 1, by simpa using hmem⟩
    · rintro ⟨h0, h1, hmem⟩
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · simpa using h0
        · simpa using h1
      · simpa using hmem
  · rintro ⟨σ, hfin, M, hM⟩
    refine ⟨σ, hfin, M.comap (fun v => (v 0, v 1)), ?_⟩
    ext W
    rw [DFA.accepts_comap]
    change W.map (fun v => (v 0, v 1)) ∈ M.accepts ↔ W ∈ D.relLang (D.binaryRel R)
    rw [hM, mem_relLang, mem_relLang₂]
    simp only [binaryRel, Set.mem_ofPred_eq, List.map_map, Function.comp_def]
    constructor
    · rintro ⟨h0, h1, hmem⟩
      refine ⟨fun i => ?_, hmem⟩
      fin_cases i
      · exact h0
      · exact h1
    · rintro ⟨h, hmem⟩
      exact ⟨h 0, h 1, hmem⟩

/-- Padding a tuple of traces into a common-length word in `relLang`. -/
theorem exists_word_of_mem_rel {k : ℕ} {R : Set (Fin k → D.TraceMonoid)}
    {x : Fin k → D.TraceMonoid} (hx : x ∈ R) :
    ∃ W : List (Fin k → IndepSet D),
      W ∈ D.relLang R ∧ (fun i => D.evalFNF (W.map (fun v => v i))) = x := by
  classical
  let L := Finset.univ.sup (fun i : Fin k => (D.fnf (x i)).length)
  let W : List (Fin k → IndepSet D) :=
    List.ofFn fun (j : Fin L) (i : Fin k) => (D.fnf (x i)).getD j.val (IndepSet.empty D)
  have htrack : ∀ i : Fin k,
      W.map (fun v => v i) =
        D.fnf (x i) ++ List.replicate (L - (D.fnf (x i)).length) (IndepSet.empty D) := by
    intro i
    have hle : (D.fnf (x i)).length ≤ L :=
      Finset.le_sup (f := fun i : Fin k => (D.fnf (x i)).length) (Finset.mem_univ i)
    apply List.ext_getElem
    · simp [W]; omega
    · intro j hj1 hj2
      simp only [W, List.getElem_map, List.getElem_ofFn, List.getD_eq_getElem?_getD]
      by_cases hj : j < (D.fnf (x i)).length
      · rw [List.getElem_append_left hj, List.getElem?_eq_getElem hj]
        rfl
      · rw [List.getElem_append_right (by omega), List.getElem_replicate,
          List.getElem?_eq_none (by omega)]
        rfl
  have heval : (fun i => D.evalFNF (W.map (fun v => v i))) = x := by
    funext i
    rw [htrack i, D.evalFNF_append_replicate_empty, D.evalFNF_fnf]
  refine ⟨W, ⟨fun i => ?_, heval.symm ▸ hx⟩, heval⟩
  rw [htrack i]
  exact ((D.isFNF_iff).mp (D.isFNF_fnf (x i))).1.append_replicate_empty _

/-- Concrete example from `main.tex` lines 938–950: for nonempty independent sets `A, B ∈ 𝔉`,
the language `L_{([A][A], [B])}` consists of `(A, B)(A, ∅)(∅, ∅)^m` for `m ∈ ℕ`. -/
theorem example_relLang_pair_square {A B : IndepSet D}
    (hA : A.toFinset.Nonempty) (hB : B.toFinset.Nonempty) :
    D.relLang₂ {(A.toTrace * A.toTrace, B.toTrace)} =
      {W | ∃ m : ℕ,
        W = (A, B) :: (A, IndepSet.empty D) ::
          List.replicate m (IndepSet.empty D, IndepSet.empty D)} := by
  classical
  have hAA_fnf : D.IsFNF [A, A] := by
    rw [D.isFNF_iff]
    refine ⟨?_, fun X hX => ?_⟩
    · rw [D.isEFNF_cons_cons]
      exact ⟨D.subset_depSet _, D.isEFNF_singleton _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl <;> exact hA
  have hB_fnf : D.IsFNF [B] := (D.isFNF_iff).mpr ⟨D.isEFNF_singleton _, fun X hX => by
    simp only [List.mem_singleton] at hX; exact hX ▸ hB⟩
  ext W
  rw [mem_relLang₂]
  change _ ↔ ∃ m : ℕ, W = (A, B) :: (A, IndepSet.empty D) ::
    List.replicate m (IndepSet.empty D, IndepSet.empty D)
  simp only [Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hW1, hW2, he1, he2⟩
    have hfnf1 : D.fnf (A.toTrace * A.toTrace) = [A, A] := by
      have := D.fnf_evalFNF hAA_fnf
      simpa using this
    have hfnf2 : D.fnf B.toTrace = [B] := by
      have := D.fnf_evalFNF hB_fnf
      simpa using this
    obtain ⟨m1, hm1⟩ := (D.isEFNF_and_evalFNF_eq_iff).mp ⟨hW1, he1⟩
    obtain ⟨m2, hm2⟩ := (D.isEFNF_and_evalFNF_eq_iff).mp ⟨hW2, he2⟩
    rw [hfnf1] at hm1
    rw [hfnf2] at hm2
    have hlen1 := congrArg List.length hm1
    have hlen2 := congrArg List.length hm2
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate] at hlen1 hlen2
    have hm2_eq : m2 = m1 + 1 := by omega
    refine ⟨m1, ?_⟩
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      have h1 : (W.map Prod.fst)[i]'(by simpa using hi1) = W[i].1 := List.getElem_map _
      have h2 : (W.map Prod.snd)[i]'(by simpa using hi1) = W[i].2 := List.getElem_map _
      apply Prod.ext
      · rw [← h1]
        have h1' : (W.map Prod.fst)[i]'(by simpa using hi1) =
            ([A, A] ++ List.replicate m1 (IndepSet.empty D))[i]'(by rw [← hm1]; simpa using hi1) :=
          by simp only [hm1]
        rw [h1']
        rcases i with _ | _ | i <;> simp
      · rw [← h2]
        have h2' : (W.map Prod.snd)[i]'(by simpa using hi1) =
            ([B] ++ List.replicate m2 (IndepSet.empty D))[i]'(by rw [← hm2]; simpa using hi1) :=
          by simp only [hm2]
        rw [h2']
        rcases i with _ | _ | i <;> simp [hm2_eq]
  · rintro ⟨m, rfl⟩
    have hm1 : ((A, B) :: (A, IndepSet.empty D) ::
        List.replicate m (IndepSet.empty D, IndepSet.empty D)).map Prod.fst =
        [A, A] ++ List.replicate m (IndepSet.empty D) := by
      simp [List.map_replicate]
    have hm2 : ((A, B) :: (A, IndepSet.empty D) ::
        List.replicate m (IndepSet.empty D, IndepSet.empty D)).map Prod.snd =
        [B] ++ List.replicate (m + 1) (IndepSet.empty D) := by
      simp [List.map_replicate, List.replicate_succ]
    rw [hm1, hm2]
    refine ⟨((D.isFNF_iff).mp hAA_fnf).1.append_replicate_empty m,
      ((D.isFNF_iff).mp hB_fnf).1.append_replicate_empty (m + 1), ?_, ?_⟩
    · rw [D.evalFNF_append_replicate_empty]; simp
    · rw [D.evalFNF_append_replicate_empty]; simp

/-! ### Effective `FinNFA` Specification and Closure Operations -/

/-- `A : FinNFA` effectively accepts the `k`-ary trace relation `R` under `e : IndepSet D ≃ Fin M`.
-/
def AcceptsRel {M k : ℕ} (e : IndepSet D ≃ Fin M) (A : FinNFA)
    (R : Set (Fin k → D.TraceMonoid)) : Prop :=
  ∀ W : List (Fin k → IndepSet D),
    W ∈ D.relLang R ↔ W.map (fun v => FinNFA.tupleEnc (fun i => e (v i))) ∈ A.accepts

/-- Unfolding characterization of `AcceptsRel`. -/
theorem acceptsRel_iff {M k : ℕ} {e : IndepSet D ≃ Fin M} {A : FinNFA}
    {R : Set (Fin k → D.TraceMonoid)} :
    D.AcceptsRel e A R ↔
      ∀ W : List (Fin k → IndepSet D),
        W ∈ D.relLang R ↔ W.map (fun v => FinNFA.tupleEnc (fun i => e (v i))) ∈ A.accepts := by
  rfl

/-- `FinNFA.empty` accepts the empty `k`-ary relation `∅`. -/
theorem acceptsRel_empty {M k : ℕ} (e : IndepSet D ≃ Fin M) :
    D.AcceptsRel e FinNFA.empty (∅ : Set (Fin k → D.TraceMonoid)) := by
  intro W
  simp [mem_relLang]

/-- Any relation accepted by a `FinNFA` is fnf-automatic. -/
theorem AcceptsRel.isFNFAutomatic {M k : ℕ} {e : IndepSet D ≃ Fin M} {A : FinNFA}
    {R : Set (Fin k → D.TraceMonoid)} (h : D.AcceptsRel e A R) :
    D.IsFNFAutomatic R := by
  have heq : D.relLang R =
      List.map (fun v : Fin k → IndepSet D => FinNFA.tupleEnc (fun i => e (v i))) ⁻¹'
        A.accepts := by
    ext W; exact h W
  rw [IsFNFAutomatic, heq]
  exact A.isRegular_comap _

/-- Every fnf-automatic relation over a finite alphabet is accepted by some `FinNFA`. -/
theorem exists_finNFA_of_isFNFAutomatic {M k : ℕ} (e : IndepSet D ≃ Fin M)
    {R : Set (Fin k → D.TraceMonoid)} (hR : D.IsFNFAutomatic R) :
    ∃ A : FinNFA, D.AcceptsRel e A R := by
  let enc : (Fin k → IndepSet D) ↪ ℕ :=
    ⟨fun v => FinNFA.tupleEnc (fun i => e (v i)), fun v w h => by
      have h' := FinNFA.tupleEnc_inj h
      funext i
      exact e.injective (congrFun h' i)⟩
  have : Finite (IndepSet D) := Finite.of_equiv (Fin M) e.symm
  exact FinNFA.exists_finNFA_of_isRegular enc hR

/-- `AcceptsRel` for binary relations via `FinNFA` over pair codes `a + M * b`. -/
def AcceptsRel₂ {M : ℕ} (e : IndepSet D ≃ Fin M) (A : FinNFA)
    (R : Set (D.TraceMonoid × D.TraceMonoid)) : Prop :=
  D.AcceptsRel e A (D.binaryRel R)

theorem acceptsRel₂_def {M : ℕ} {e : IndepSet D ≃ Fin M} {A : FinNFA}
    {R : Set (D.TraceMonoid × D.TraceMonoid)} :
    D.AcceptsRel₂ e A R ↔ D.AcceptsRel e A (D.binaryRel R) := by rfl

theorem AcceptsRel₂.isFNFAutomatic {M : ℕ} {e : IndepSet D ≃ Fin M} {A : FinNFA}
    {R : Set (D.TraceMonoid × D.TraceMonoid)} (h : D.AcceptsRel₂ e A R) :
    D.IsFNFAutomatic (D.binaryRel R) :=
  AcceptsRel.isFNFAutomatic D h

theorem acceptsRel₂_iff {M : ℕ} {e : IndepSet D ≃ Fin M} {A : FinNFA}
    {R : Set (D.TraceMonoid × D.TraceMonoid)} :
    D.AcceptsRel₂ e A R ↔
      ∀ W : List (IndepSet D × IndepSet D),
        W ∈ D.relLang₂ R ↔
          W.map (fun p => (e p.1).val + M * (e p.2).val) ∈ A.accepts := by
  constructor
  · intro h W
    let W' : List (Fin 2 → IndepSet D) := W.map (fun p i => if i = 0 then p.1 else p.2)
    have hW := h W'
    have hmap : W'.map (fun v => FinNFA.tupleEnc (fun i => e (v i))) =
        W.map (fun p => (e p.1).val + M * (e p.2).val) := by
      simp [W', FinNFA.tupleEnc_fin2, List.map_map, Function.comp_def]
    rw [hmap] at hW
    rw [← hW, mem_relLang, mem_relLang₂]
    simp only [binaryRel, W', Set.mem_ofPred_eq, List.map_map, Function.comp_def]
    constructor
    · rintro ⟨h0, h1, hmem⟩
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · simpa using h0
        · simpa using h1
      · simpa using hmem
    · rintro ⟨htr, hmem⟩
      exact ⟨by simpa using htr 0, by simpa using htr 1, by simpa using hmem⟩
  · intro h W
    let W' : List (IndepSet D × IndepSet D) := W.map (fun v => (v 0, v 1))
    have hW := h W'
    have hmap : W'.map (fun p => (e p.1).val + M * (e p.2).val) =
        W.map (fun v => FinNFA.tupleEnc (fun i => e (v i))) := by
      simp [W', FinNFA.tupleEnc_fin2, List.map_map, Function.comp_def]
    rw [hmap] at hW
    rw [← hW, mem_relLang, mem_relLang₂]
    simp only [binaryRel, W', Set.mem_ofPred_eq, List.map_map, Function.comp_def]
    constructor
    · rintro ⟨htr, hmem⟩
      exact ⟨htr 0, htr 1, hmem⟩
    · rintro ⟨h0, h1, hmem⟩
      refine ⟨fun i => ?_, hmem⟩
      fin_cases i
      · exact h0
      · exact h1

/-- `AcceptsRel` for unary trace languages `L ⊆ 𝕄`. -/
def AcceptsRel₁ {M : ℕ} (e : IndepSet D ≃ Fin M) (A : FinNFA)
    (L : Set D.TraceMonoid) : Prop :=
  D.AcceptsRel e A (D.unaryRel L)

theorem acceptsRel₁_def {M : ℕ} {e : IndepSet D ≃ Fin M} {A : FinNFA}
    {L : Set D.TraceMonoid} :
    D.AcceptsRel₁ e A L ↔ D.AcceptsRel e A (D.unaryRel L) := by rfl

theorem AcceptsRel₁.isFNFAutomatic {M : ℕ} {e : IndepSet D ≃ Fin M} {A : FinNFA}
    {L : Set D.TraceMonoid} (h : D.AcceptsRel₁ e A L) :
    D.IsFNFAutomatic (D.unaryRel L) :=
  AcceptsRel.isFNFAutomatic D h

theorem acceptsRel₁_iff {M : ℕ} {e : IndepSet D ≃ Fin M} {A : FinNFA}
    {L : Set D.TraceMonoid} :
    D.AcceptsRel₁ e A L ↔
      ∀ W : List (IndepSet D), W ∈ D.relLang₁ L ↔ W.map (fun a => (e a).val) ∈ A.accepts := by
  constructor
  · intro h W
    have hW := h (W.map (fun a _ => a))
    have hmap : (W.map (fun a (_ : Fin 1) => a)).map
        (fun v => FinNFA.tupleEnc (fun i => e (v i))) = W.map (fun a => (e a).val) := by
      simp [FinNFA.tupleEnc_fin1, List.map_map, Function.comp_def]
    rw [hmap] at hW
    rw [← hW, mem_relLang, mem_relLang₁]
    simp only [unaryRel, Set.mem_ofPred_eq, List.map_map, Function.comp_def, List.map_id']
    exact ⟨fun ⟨he, hm⟩ => ⟨fun _ => he, hm⟩, fun ⟨he, hm⟩ => ⟨he 0, hm⟩⟩
  · intro h W
    have hW := h (W.map (fun v => v 0))
    have hmap : (W.map (fun v => v 0)).map (fun a => (e a).val) =
        W.map (fun v => FinNFA.tupleEnc (fun i => e (v i))) := by
      simp [FinNFA.tupleEnc_fin1, List.map_map, Function.comp_def]
    rw [hmap] at hW
    rw [← hW, mem_relLang, mem_relLang₁]
    simp only [unaryRel, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨he, hm⟩
      exact ⟨he 0, hm⟩
    · rintro ⟨he, hm⟩
      exact ⟨fun i => by fin_cases i; exact he, hm⟩

end DependenceAlphabet

/-! ### Correctness of Effective `FinNFA` Constructions and Closure Theorems -/

namespace DependenceAlphabet

variable {α : Type u} (D : DependenceAlphabet α)

/-- Boolean `eFNF` transition predicate on encoded independent sets `< M`. -/
def efnfStepFn [DecidableRel D.rel] {M : ℕ} (e : IndepSet D ≃ Fin M)
    (a b : ℕ) : Bool :=
  if ha : a < M then
    if hb : b < M then
      decide (∀ x ∈ (e.symm ⟨b, hb⟩).toFinset, ∃ y ∈ (e.symm ⟨a, ha⟩).toFinset, D.rel y x)
    else false
  else false

/-- Full boolean specification of `efnfStepFn`, including out-of-range indices. -/
theorem efnfStepFn_eq_true_iff [DecidableRel D.rel] {M : ℕ}
    (e : IndepSet D ≃ Fin M) (a b : ℕ) :
    D.efnfStepFn e a b = true ↔
      ∃ ha : a < M, ∃ hb : b < M,
        ∀ x ∈ (e.symm ⟨b, hb⟩).toFinset, ∃ y ∈ (e.symm ⟨a, ha⟩).toFinset, D.rel y x := by
  unfold efnfStepFn
  split_ifs with ha hb
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha]

theorem efnfStepFn_eq_true [DecidableRel D.rel] {M : ℕ}
    (e : IndepSet D ≃ Fin M) (A B : IndepSet D) :
    D.efnfStepFn e (e A).val (e B).val = true ↔
      (B.toFinset : Set α) ⊆ D.depSet (A.toFinset : Set α) := by
  simp only [efnfStepFn, (e A).isLt, (e B).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply,
    decide_eq_true_eq]
  constructor
  · intro h x hx
    exact (D.mem_depSet).mpr (h x hx)
  · intro h x hx
    exact (D.mem_depSet).mp (h hx)

/-- `FinNFA.efnfNFA` accepts `eFNF` (`L_{univ}` on 1 track). -/
theorem acceptsRel₁_efnfNFA [DecidableRel D.rel] {M : ℕ}
    (e : IndepSet D ≃ Fin M) :
    D.AcceptsRel₁ e (FinNFA.efnfNFA M (D.efnfStepFn e)) Set.univ := by
  rw [acceptsRel₁_iff]
  intro W
  rw [FinNFA.mem_accepts_efnfNFA, mem_relLang₁, D.isEFNF_iff]
  simp only [Set.mem_univ, and_true, List.mem_map, List.length_map]
  constructor
  · intro hW
    refine ⟨by rintro _ ⟨A, _, rfl⟩; exact (e A).isLt, fun i hi => ?_⟩
    simp only [List.getElem_map]
    exact (D.efnfStepFn_eq_true e _ _).mpr (hW i hi)
  · rintro ⟨_, hstep⟩ i hi
    have h := hstep i hi
    simp only [List.getElem_map] at h
    exact (D.efnfStepFn_eq_true e _ _).mp h

/-- `FinNFA.efnfTupleNFA` accepts `L_{univ}` on `k` tracks. -/
theorem acceptsRel_efnfTupleNFA [DecidableRel D.rel] {M k : ℕ}
    (e : IndepSet D ≃ Fin M) :
    D.AcceptsRel e (FinNFA.efnfTupleNFA M (D.efnfStepFn e) k)
      (Set.univ : Set (Fin k → D.TraceMonoid)) := by
  intro W
  rw [mem_relLang, FinNFA.mem_accepts_efnfTupleNFA]
  simp only [Set.mem_univ, and_true, List.mem_map]
  have hcoord : ∀ i : Fin k,
      (W.map (fun v => FinNFA.tupleEnc (fun j => e (v j)))).map (FinNFA.coordOf M i.val) =
      (W.map (fun v => v i)).map (fun A => (e A).val) := by
    intro i
    simp [List.map_map, Function.comp_def, FinNFA.coordOf_tupleEnc]
  constructor
  · intro hW
    refine ⟨by rintro _ ⟨v, _, rfl⟩; exact FinNFA.tupleEnc_lt _, fun i hi => ?_⟩
    rw [hcoord ⟨i, hi⟩]
    exact ((D.acceptsRel₁_iff.mp (D.acceptsRel₁_efnfNFA e)) (W.map (fun v => v ⟨i, hi⟩))).mp
      ⟨hW ⟨i, hi⟩, trivial⟩
  · rintro ⟨_, htracks⟩ i
    have hi := htracks i.val i.isLt
    rw [hcoord i] at hi
    exact (((D.acceptsRel₁_iff.mp (D.acceptsRel₁_efnfNFA e)) (W.map (fun v => v i))).mpr hi).1

/-- The set of all words in extended Foata normal form is regular (`main.tex` line 961). -/
theorem isRegular_eFNF [Finite α] :
    Language.IsRegular ({W : List (IndepSet D) | D.IsEFNF W} : Language (IndepSet D)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let e : IndepSet D ≃ Fin (Fintype.card (IndepSet D)) := Fintype.equivFin (IndepSet D)
  have h := (D.acceptsRel₁_efnfNFA e).isFNFAutomatic
  rw [D.isFNFAutomatic_unaryRel_iff] at h
  simpa [relLang₁] using h

/-- `FinNFA.eqTrackNFA` accepts `{(x_0, ..., x_{k-1}) | x_i = x_j}`. -/
theorem acceptsRel_eqTrackNFA [DecidableRel D.rel] {M k : ℕ}
    (e : IndepSet D ≃ Fin M) (i j : Fin k) :
    D.AcceptsRel e (FinNFA.eqTrackNFA M (D.efnfStepFn e) k i.val j.val) {x | x i = x j} := by
  intro W
  rw [FinNFA.mem_accepts_eqTrackNFA, ← D.acceptsRel_efnfTupleNFA e W, mem_relLang, mem_relLang]
  simp only [Set.mem_univ, and_true, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨hW, heq⟩
    refine ⟨hW, ?_⟩
    have htracks : W.map (fun v => v i) = W.map (fun v => v j) :=
      D.eq_of_isEFNF_of_evalFNF_eq (hW i) (hW j) (by simp) heq
    rintro c ⟨v, hv, rfl⟩
    refine ⟨FinNFA.tupleEnc_lt _, ?_⟩
    rw [FinNFA.coordOf_tupleEnc, FinNFA.coordOf_tupleEnc]
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
    have hget : (W.map (fun v => v i))[t]? = (W.map (fun v => v j))[t]? :=
      congrArg (·[t]?) htracks
    rw [List.getElem?_eq_getElem (by simpa using ht),
      List.getElem?_eq_getElem (by simpa using ht), List.getElem_map, List.getElem_map] at hget
    rw [Option.some.inj hget]
  · rintro ⟨hW, hfilt⟩
    refine ⟨hW, ?_⟩
    have htracks : W.map (fun v => v i) = W.map (fun v => v j) := by
      apply List.ext_getElem
      · simp
      · intro t ht1 _
        simp only [List.getElem_map]
        have hmem : W[t]'(by simpa using ht1) ∈ W := List.getElem_mem _
        have h := (hfilt _ ⟨W[t]'(by simpa using ht1), hmem, rfl⟩).2
        rw [FinNFA.coordOf_tupleEnc, FinNFA.coordOf_tupleEnc] at h
        exact e.injective (Fin.ext h)
    rw [htracks]

/-- `FinNFA.idRelNFA` accepts the identity relation `Id_𝕄 = {(x, x) | x ∈ 𝕄}`. -/
theorem acceptsRel₂_idRelNFA [DecidableRel D.rel] {M : ℕ}
    (e : IndepSet D ≃ Fin M) :
    D.AcceptsRel₂ e (FinNFA.idRelNFA M (D.efnfStepFn e)) {p | p.1 = p.2} := by
  rw [FinNFA.idRelNFA_eq]
  exact D.acceptsRel_eqTrackNFA e 0 1

/-- The identity relation `Id_𝕄` is fnf-automatic (`main.tex` lines 961–963). -/
theorem isFNFAutomatic_id [Finite α] :
    D.IsFNFAutomatic (D.binaryRel {p : D.TraceMonoid × D.TraceMonoid | p.1 = p.2}) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  exact (D.acceptsRel₂_idRelNFA (Fintype.equivFin (IndepSet D))).isFNFAutomatic

/-- Effective union closure of `AcceptsRel`. -/
theorem AcceptsRel.union {M k : ℕ} {e : IndepSet D ≃ Fin M} {A₁ A₂ : FinNFA}
    {R₁ R₂ : Set (Fin k → D.TraceMonoid)}
    (h₁ : D.AcceptsRel e A₁ R₁) (h₂ : D.AcceptsRel e A₂ R₂) :
    D.AcceptsRel e (A₁.union A₂) (R₁ ∪ R₂) := by
  intro W
  rw [FinNFA.accepts_union, Language.mem_add, ← h₁ W, ← h₂ W, mem_relLang, mem_relLang,
    mem_relLang, Set.mem_union]
  tauto

/-- Effective intersection closure of `AcceptsRel`. -/
theorem AcceptsRel.inter {M k : ℕ} {e : IndepSet D ≃ Fin M} {A₁ A₂ : FinNFA}
    {R₁ R₂ : Set (Fin k → D.TraceMonoid)}
    (h₁ : D.AcceptsRel e A₁ R₁) (h₂ : D.AcceptsRel e A₂ R₂) :
    D.AcceptsRel e (A₁.inter A₂) (R₁ ∩ R₂) := by
  intro W
  rw [FinNFA.accepts_inter, Language.mem_inf, ← h₁ W, ← h₂ W, mem_relLang, mem_relLang,
    mem_relLang, Set.mem_inter_iff]
  tauto

/-- Effective complement closure of `AcceptsRel`. -/
theorem AcceptsRel.compl [DecidableRel D.rel] {M k : ℕ}
    {e : IndepSet D ≃ Fin M} {A : FinNFA} {R : Set (Fin k → D.TraceMonoid)}
    (h : D.AcceptsRel e A R) :
    D.AcceptsRel e (FinNFA.complRelNFA M (D.efnfStepFn e) k A) Rᶜ := by
  intro W
  rw [FinNFA.mem_accepts_complRelNFA, ← h W, ← D.acceptsRel_efnfTupleNFA e W, mem_relLang,
    mem_relLang, mem_relLang]
  simp only [Set.mem_univ, and_true, Set.mem_compl_iff, List.mem_map]
  constructor
  · rintro ⟨hW, hnot⟩
    exact ⟨by rintro _ ⟨v, _, rfl⟩; exact FinNFA.tupleEnc_lt _, fun hR => hnot hR.2, hW⟩
  · rintro ⟨_, hnot, hW⟩
    exact ⟨hW, fun hR => hnot ⟨hW, hR⟩⟩

/-- Effective coordinate reindexing / lifting closure of `AcceptsRel`. -/
theorem AcceptsRel.lift [DecidableRel D.rel] {M k j : ℕ}
    {e : IndepSet D ≃ Fin M} {A : FinNFA} {R : Set (Fin j → D.TraceMonoid)}
    (f : Fin j → Fin k) (h : D.AcceptsRel e A R) :
    D.AcceptsRel e (FinNFA.liftRelNFA M (D.efnfStepFn e) k (List.ofFn fun i => (f i).val) A)
      {x : Fin k → D.TraceMonoid | (fun i => x (f i)) ∈ R} := by
  intro W
  rw [FinNFA.mem_accepts_liftRelNFA, ← D.acceptsRel_efnfTupleNFA e W]
  have hmap : (W.map (fun v => FinNFA.tupleEnc (fun i => e (v i)))).map
        (FinNFA.reindexCode M (List.ofFn fun i => (f i).val)) =
      (W.map (fun v i => v (f i))).map (fun v => FinNFA.tupleEnc (fun i => e (v i))) := by
    simp only [List.map_map, Function.comp_def, FinNFA.reindexCode_tupleEnc]
  rw [hmap, ← h (W.map (fun v i => v (f i))), mem_relLang, mem_relLang, mem_relLang]
  simp only [Set.mem_univ, and_true, Set.mem_ofPred_eq, List.mem_map, List.map_map,
    Function.comp_def]
  constructor
  · rintro ⟨hW, hR⟩
    exact ⟨by rintro _ ⟨v, _, rfl⟩; exact FinNFA.tupleEnc_lt _, ⟨fun i => hW (f i), hR⟩, hW⟩
  · rintro ⟨_, ⟨_, hR⟩, hW⟩
    exact ⟨hW, hR⟩

/-- Effective inversion `ℜ⁻¹ = {(x_k, ..., x_1) | (x_1, ..., x_k) ∈ ℜ}` (`main.tex` line 966). -/
theorem AcceptsRel.inv {M k : ℕ} {e : IndepSet D ≃ Fin M} {A : FinNFA}
    {R : Set (Fin k → D.TraceMonoid)} (h : D.AcceptsRel e A R) :
    D.AcceptsRel e (FinNFA.invRelNFA M k A) {x | (fun i => x i.rev) ∈ R} := by
  intro W
  have hrev_list : (List.range k).reverse = List.ofFn (fun i : Fin k => i.rev.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hik : i < k := by simpa using hi1
      simp only [List.getElem_reverse, List.length_range, List.getElem_range, List.getElem_ofFn,
        Fin.val_rev]
      omega
  rw [FinNFA.mem_accepts_invRelNFA, hrev_list]
  have hmap : (W.map (fun v => FinNFA.tupleEnc (fun i => e (v i)))).map
        (FinNFA.reindexCode M (List.ofFn fun i : Fin k => i.rev.val)) =
      (W.map (fun v i => v i.rev)).map (fun v => FinNFA.tupleEnc (fun i => e (v i))) := by
    simp only [List.map_map, Function.comp_def, FinNFA.reindexCode_tupleEnc]
  rw [hmap, ← h (W.map (fun v i => v i.rev)), mem_relLang, mem_relLang]
  simp only [Set.mem_ofPred_eq, List.mem_map, List.map_map, Function.comp_def]
  constructor
  · rintro ⟨hW, hR⟩
    exact ⟨by rintro _ ⟨v, _, rfl⟩; exact FinNFA.tupleEnc_lt _, fun i => hW i.rev, hR⟩
  · rintro ⟨_, hW, hR⟩
    refine ⟨fun i => ?_, hR⟩
    simpa [Fin.rev_rev] using hW i.rev

/-- Binary inversion of a binary relation `R⁻¹ = {(y, x) | (x, y) ∈ R}`. -/
theorem AcceptsRel₂.inv {M : ℕ} {e : IndepSet D ≃ Fin M} {A : FinNFA}
    {R : Set (D.TraceMonoid × D.TraceMonoid)} (h : D.AcceptsRel₂ e A R) :
    D.AcceptsRel₂ e (FinNFA.invRelNFA M 2 A) {p | (p.2, p.1) ∈ R} := by
  have hinv := (AcceptsRel.inv D h)
  have heq : {x : Fin 2 → D.TraceMonoid | (fun i => x i.rev) ∈ D.binaryRel R} =
      D.binaryRel {p | (p.2, p.1) ∈ R} := by
    ext x
    simp [binaryRel]
  rwa [heq] at hinv

/-- Effective existential projection dropping the last coordinate (`Fin.castSucc`). -/
theorem AcceptsRel.projLast {M k : ℕ} {e : IndepSet D ≃ Fin M} {A : FinNFA}
    {R : Set (Fin (k + 1) → D.TraceMonoid)} (h : D.AcceptsRel e A R) :
    D.AcceptsRel e (FinNFA.projLastNFA M k (e (IndepSet.empty D)).val A)
      {x : Fin k → D.TraceMonoid | ∃ y : D.TraceMonoid, Fin.snoc x y ∈ R} := by
  classical
  have hMpos : 0 < M := Nat.pos_of_ne_zero (by
    intro h0; have := (e (IndepSet.empty D)).isLt; omega)
  have hmod_snoc : ∀ (n : ℕ) (v : Fin (n + 1) → Fin M),
      FinNFA.tupleEnc v % M ^ n = FinNFA.tupleEnc (fun i : Fin n => v i.castSucc) := by
    intro n
    induction n with
    | zero => intro v; simp [Nat.mod_one]
    | succ n ih =>
      intro v
      have hLHS : FinNFA.tupleEnc v = (v 0).val + M * FinNFA.tupleEnc (fun i => v i.succ) :=
        FinNFA.tupleEnc_succ v
      have hRHS : FinNFA.tupleEnc (fun i : Fin (n + 1) => v i.castSucc) =
          (v 0).val + M * FinNFA.tupleEnc (fun i : Fin n => v i.castSucc.succ) :=
        FinNFA.tupleEnc_succ (fun i : Fin (n + 1) => v i.castSucc)
      rw [hLHS, hRHS, pow_succ']
      have h0 : (v 0).val < M := (v 0).isLt
      have hmod_rec := ih (fun i => v i.succ)
      have hq := Nat.div_add_mod (FinNFA.tupleEnc (fun i => v i.succ)) (M ^ n)
      have hlt2 : (v 0).val + M * (FinNFA.tupleEnc (fun i => v i.succ) % M ^ n) < M * M ^ n := by
        have hr : FinNFA.tupleEnc (fun i => v i.succ) % M ^ n < M ^ n :=
          Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
        calc (v 0).val + M * (FinNFA.tupleEnc (fun i => v i.succ) % M ^ n)
            < M + M * (FinNFA.tupleEnc (fun i => v i.succ) % M ^ n) := Nat.add_lt_add_right h0 _
          _ = M * (FinNFA.tupleEnc (fun i => v i.succ) % M ^ n + 1) := by
              rw [Nat.mul_succ, Nat.add_comm]
          _ ≤ M * M ^ n := Nat.mul_le_mul_left M hr
      have hsplit : (v 0).val + M * FinNFA.tupleEnc (fun i => v i.succ) =
          ((v 0).val + M * (FinNFA.tupleEnc (fun i => v i.succ) % M ^ n)) +
          (M * M ^ n) * (FinNFA.tupleEnc (fun i => v i.succ) / M ^ n) := by
        have : M * FinNFA.tupleEnc (fun i => v i.succ) =
            M * (M ^ n * (FinNFA.tupleEnc (fun i => v i.succ) / M ^ n) +
              FinNFA.tupleEnc (fun i => v i.succ) % M ^ n) := by rw [hq]
        rw [this, mul_add, ← mul_assoc]
        omega
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2, hmod_rec]
  intro W
  rw [FinNFA.mem_accepts_projLastNFA, mem_relLang]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hW, y, hy⟩
    let m := (D.fnf y).length
    let Wpad : List (Fin (k + 1) → IndepSet D) :=
      List.ofFn fun (j : Fin (W.length + m)) =>
        Fin.snoc
          (if hj : j.val < W.length then W[j.val]'hj else fun _ => IndepSet.empty D)
          ((D.fnf y).getD j.val (IndepSet.empty D))
    have htrack_cast : ∀ i : Fin k,
        Wpad.map (fun v => v i.castSucc) =
          W.map (fun v => v i) ++ List.replicate m (IndepSet.empty D) := by
      intro i
      apply List.ext_getElem
      · simp [Wpad]
      · intro t ht1 ht2
        simp only [Wpad, List.getElem_map, List.getElem_ofFn, Fin.snoc_castSucc]
        by_cases ht : t < W.length
        · simp only [ht, ↓reduceDIte]
          rw [List.getElem_append_left (by simpa using ht), List.getElem_map]
        · simp only [ht, ↓reduceDIte]
          rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt ht),
            List.getElem_replicate]
    have htrack_last :
        Wpad.map (fun v => v (Fin.last k)) =
          D.fnf y ++ List.replicate W.length (IndepSet.empty D) := by
      apply List.ext_getElem
      · simp [Wpad, m]; omega
      · intro t ht1 ht2
        simp only [Wpad, List.getElem_map, List.getElem_ofFn, Fin.snoc_last,
          List.getD_eq_getElem?_getD]
        by_cases ht : t < (D.fnf y).length
        · rw [List.getElem_append_left ht, List.getElem?_eq_getElem ht]; rfl
        · rw [List.getElem_append_right (by omega), List.getElem_replicate,
            List.getElem?_eq_none (by omega)]; rfl
    have hWpad_in : Wpad ∈ D.relLang R := by
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_ i
        · rw [htrack_last]; exact ((D.isFNF_iff).mp (D.isFNF_fnf y)).1.append_replicate_empty _
        · intro j; rw [htrack_cast j]; exact (hW j).append_replicate_empty _
      · convert hy using 1
        funext i
        refine Fin.lastCases ?_ ?_ i
        · rw [htrack_last, D.evalFNF_append_replicate_empty, D.evalFNF_fnf, Fin.snoc_last]
        · intro j; rw [htrack_cast j, D.evalFNF_append_replicate_empty, Fin.snoc_castSucc]
    refine ⟨m, Wpad.map (fun v => FinNFA.tupleEnc (fun i => e (v i))),
      (h Wpad).mp hWpad_in, fun c hc => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc; exact FinNFA.tupleEnc_lt _, ?_⟩
    apply List.ext_getElem
    · simp [Wpad]
    · intro t ht1 ht2
      simp only [List.getElem_map, Wpad, List.getElem_ofFn, hmod_snoc, Fin.snoc_castSucc]
      by_cases ht : t < W.length
      · simp only [ht, ↓reduceDIte]
        rw [List.getElem_append_left (by simpa using ht), List.getElem_map]
      · simp only [ht, ↓reduceDIte]
        rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt ht),
          List.getElem_replicate, FinNFA.constTupleCode_eq_tupleEnc]
  · rintro ⟨m, u, huA, hubound, hmap⟩
    let dec (c : ℕ) (i : Fin (k + 1)) : IndepSet D :=
      e.symm ⟨FinNFA.coordOf M i.val c, FinNFA.coordOf_lt hMpos _ _⟩
    let U : List (Fin (k + 1) → IndepSet D) := u.map dec
    have hU_enc : U.map (fun v => FinNFA.tupleEnc (fun i => e (v i))) = u := by
      apply List.ext_getElem
      · simp [U]
      · intro t ht1 _
        simp only [U, List.getElem_map, dec, Equiv.apply_symm_apply]
        obtain ⟨v, hv⟩ := FinNFA.tupleEnc_surj hMpos (hubound u[t] (List.getElem_mem _))
        rw [← hv]
        congr 1
        funext i
        apply Fin.ext
        exact FinNFA.coordOf_tupleEnc v i
    have hU_rel : U ∈ D.relLang R := (h U).mpr (hU_enc ▸ huA)
    obtain ⟨hU_efnf, hU_mem⟩ := (mem_relLang D).mp hU_rel
    have htrack_eq : ∀ i : Fin k,
        U.map (fun v => v i.castSucc) =
          W.map (fun v => v i) ++ List.replicate m (IndepSet.empty D) := by
      intro i
      have hlen_u : u.length = W.length + m := by
        have := congrArg List.length hmap
        simpa using this
      apply List.ext_getElem
      · simp [U, hlen_u]
      · intro t ht1 _
        have htu : t < u.length := by simpa [U] using ht1
        have hmt_opt := congrArg (·[t]?) hmap
        rw [List.getElem?_eq_getElem (by simpa using htu),
          List.getElem?_eq_getElem (by simp [hlen_u] at htu ⊢; omega)] at hmt_opt
        have hmt := Option.some.inj hmt_opt
        simp only [List.getElem_map] at hmt
        have hct_opt := congrArg (·[t]?) hU_enc
        rw [List.getElem?_eq_getElem (by simpa [U] using htu),
          List.getElem?_eq_getElem htu] at hct_opt
        have hct : FinNFA.tupleEnc (fun j => e ((U[t]'(by simpa [U] using htu)) j)) = u[t]'htu := by
          simpa using Option.some.inj hct_opt
        have hmod : (u[t]'htu) % M ^ k =
            FinNFA.tupleEnc (fun j : Fin k => e ((U[t]'(by simpa [U] using htu)) j.castSucc)) := by
          rw [← hct, hmod_snoc]
        rw [hmod] at hmt
        by_cases ht : t < W.length
        · rw [List.getElem_append_left (by simpa using ht)] at hmt
          simp only [List.getElem_map] at hmt
          have hinj := FinNFA.tupleEnc_inj hmt
          have hi := congrFun hinj i
          rw [List.getElem_map, List.getElem_append_left (by simpa using ht), List.getElem_map]
          simpa [U] using e.injective hi
        · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt ht),
            List.getElem_replicate, FinNFA.constTupleCode_eq_tupleEnc] at hmt
          have hinj := FinNFA.tupleEnc_inj hmt
          have hi := congrFun hinj i
          rw [List.getElem_map,
            List.getElem_append_right (by simpa using Nat.le_of_not_lt ht), List.getElem_replicate]
          exact e.injective hi
    refine ⟨fun i => ?_, D.evalFNF (U.map (fun v => v (Fin.last k))), ?_⟩
    · have h1 := hU_efnf i.castSucc
      rw [htrack_eq i] at h1
      have h1' : D.IsEFNF ([] ++ W.map (fun v => v i) ++ List.replicate m (IndepSet.empty D)) := by
        simpa using h1
      exact h1'.infix
    · convert hU_mem using 1
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        simp only [Fin.snoc_castSucc, htrack_eq j, D.evalFNF_append_replicate_empty]

/-- Relational composition `R₁ ∘ R₂ = {(x, z) | ∃ y, (x, y) ∈ R₁ ∧ (y, z) ∈ R₂}`. -/
def relComp (R₁ R₂ : Set (D.TraceMonoid × D.TraceMonoid)) :
    Set (D.TraceMonoid × D.TraceMonoid) :=
  {p | ∃ y, (p.1, y) ∈ R₁ ∧ (y, p.2) ∈ R₂}

theorem mem_relComp {R₁ R₂ : Set (D.TraceMonoid × D.TraceMonoid)}
    {p : D.TraceMonoid × D.TraceMonoid} :
    p ∈ D.relComp R₁ R₂ ↔ ∃ y, (p.1, y) ∈ R₁ ∧ (y, p.2) ∈ R₂ := by rfl

/-- Effective composition closure (`main.tex` lines 970–1007): `compRelNFA` accepts `R₁ ∘ R₂`. -/
theorem AcceptsRel₂.comp {M : ℕ} {e : IndepSet D ≃ Fin M} {A₁ A₂ : FinNFA}
    {R₁ R₂ : Set (D.TraceMonoid × D.TraceMonoid)}
    (h₁ : D.AcceptsRel₂ e A₁ R₁) (h₂ : D.AcceptsRel₂ e A₂ R₂) :
    D.AcceptsRel₂ e (FinNFA.compRelNFA M (e (IndepSet.empty D)).val A₁ A₂) (D.relComp R₁ R₂) := by
  classical
  have hMpos : 0 < M := Nat.pos_of_ne_zero (by
    intro h0; have := (e (IndepSet.empty D)).isLt; omega)
  have h01 : ∀ v : Fin 3 → Fin M,
      FinNFA.reindexCode M [0, 1] (FinNFA.tupleEnc v) = (v 0).val + M * (v 1).val := by
    intro v
    have h := FinNFA.reindexCode_tupleEnc v ![0, 1]
    simpa [FinNFA.tupleEnc_fin2] using h
  have h12 : ∀ v : Fin 3 → Fin M,
      FinNFA.reindexCode M [1, 2] (FinNFA.tupleEnc v) = (v 1).val + M * (v 2).val := by
    intro v
    have h := FinNFA.reindexCode_tupleEnc v ![1, 2]
    simpa [FinNFA.tupleEnc_fin2] using h
  have h02 : ∀ v : Fin 3 → Fin M,
      FinNFA.reindexCode M [0, 2] (FinNFA.tupleEnc v) = (v 0).val + M * (v 2).val := by
    intro v
    have h := FinNFA.reindexCode_tupleEnc v ![0, 2]
    simpa [FinNFA.tupleEnc_fin2] using h
  rw [acceptsRel₂_iff] at h₁ h₂ ⊢
  intro W
  rw [FinNFA.mem_accepts_compRelNFA, mem_relLang₂]
  simp only [relComp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hW1, hW2, y, hy1, hy2⟩
    let m := (D.fnf y).length
    let U : List (Fin 3 → IndepSet D) :=
      List.ofFn fun (j : Fin (W.length + m)) =>
        ![if hj : j.val < W.length then (W[j.val]'hj).1 else IndepSet.empty D,
          (D.fnf y).getD j.val (IndepSet.empty D),
          if hj : j.val < W.length then (W[j.val]'hj).2 else IndepSet.empty D]
    have hU0 : U.map (fun v => v 0) = W.map Prod.fst ++ List.replicate m (IndepSet.empty D) := by
      apply List.ext_getElem
      · simp [U]
      · intro t ht1 ht2
        simp only [U, List.getElem_map, List.getElem_ofFn, Matrix.cons_val_zero]
        by_cases ht : t < W.length
        · simp only [ht, ↓reduceDIte]
          rw [List.getElem_append_left (by simpa using ht), List.getElem_map]
        · simp only [ht, ↓reduceDIte]
          rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt ht),
            List.getElem_replicate]
    have hU1 : U.map (fun v => v 1) = D.fnf y ++ List.replicate W.length (IndepSet.empty D) := by
      apply List.ext_getElem
      · simp [U, m]; omega
      · intro t ht1 ht2
        simp only [U, List.getElem_map, List.getElem_ofFn, Matrix.cons_val_one,
          Matrix.cons_val_zero, List.getD_eq_getElem?_getD]
        by_cases ht : t < (D.fnf y).length
        · rw [List.getElem_append_left ht, List.getElem?_eq_getElem ht]; rfl
        · rw [List.getElem_append_right (by omega), List.getElem_replicate,
            List.getElem?_eq_none (by omega)]; rfl
    have hU2 : U.map (fun v => v 2) = W.map Prod.snd ++ List.replicate m (IndepSet.empty D) := by
      apply List.ext_getElem
      · simp [U]
      · intro t ht1 ht2
        simp only [U, List.getElem_map, List.getElem_ofFn, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
        by_cases ht : t < W.length
        · simp only [ht, ↓reduceDIte]
          rw [List.getElem_append_left (by simpa using ht), List.getElem_map]
        · simp only [ht, ↓reduceDIte]
          rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt ht),
            List.getElem_replicate]
    let u : List ℕ := U.map (fun v => FinNFA.tupleEnc (fun i => e (v i)))
    have hU_bound : ∀ c ∈ u, c < M ^ 3 := by
      intro c hc
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      exact FinNFA.tupleEnc_lt _
    have h1_in : u.map (FinNFA.reindexCode M [0, 1]) ∈ A₁.accepts := by
      have hmap01 : u.map (FinNFA.reindexCode M [0, 1]) =
          (U.map (fun v => (v 0, v 1))).map (fun p => (e p.1).val + M * (e p.2).val) := by
        simp only [u, List.map_map, Function.comp_def, h01]
      rw [hmap01, ← h₁, mem_relLang₂]
      simp only [List.map_map, Function.comp_def, hU0, hU1, D.evalFNF_append_replicate_empty,
        D.evalFNF_fnf]
      exact ⟨hW1.append_replicate_empty m,
        ((D.isFNF_iff).mp (D.isFNF_fnf y)).1.append_replicate_empty _, hy1⟩
    have h2_in : u.map (FinNFA.reindexCode M [1, 2]) ∈ A₂.accepts := by
      have hmap12 : u.map (FinNFA.reindexCode M [1, 2]) =
          (U.map (fun v => (v 1, v 2))).map (fun p => (e p.1).val + M * (e p.2).val) := by
        simp only [u, List.map_map, Function.comp_def, h12]
      rw [hmap12, ← h₂, mem_relLang₂]
      simp only [List.map_map, Function.comp_def, hU1, hU2, D.evalFNF_append_replicate_empty,
        D.evalFNF_fnf]
      exact ⟨((D.isFNF_iff).mp (D.isFNF_fnf y)).1.append_replicate_empty _,
        hW2.append_replicate_empty m, hy2⟩
    refine ⟨m, u, hU_bound, h1_in, h2_in, ?_⟩
    apply List.ext_getElem
    · simp [u, U]
    · intro t ht1 ht2
      simp only [u, U, List.getElem_map, List.getElem_ofFn, h02, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      by_cases ht : t < W.length
      · simp only [ht, ↓reduceDIte]
        rw [List.getElem_append_left (by simpa using ht), List.getElem_map]
      · simp only [ht, ↓reduceDIte]
        rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt ht), List.getElem_replicate]
  · rintro ⟨m, u, hubound, hu1, hu2, hmap⟩
    let dec (c : ℕ) (i : Fin 3) : IndepSet D :=
      e.symm ⟨FinNFA.coordOf M i.val c, FinNFA.coordOf_lt hMpos _ _⟩
    let U : List (Fin 3 → IndepSet D) := u.map dec
    have hU_enc : U.map (fun v => FinNFA.tupleEnc (fun i => e (v i))) = u := by
      apply List.ext_getElem
      · simp [U]
      · intro t ht1 _
        simp only [U, List.getElem_map, dec, Equiv.apply_symm_apply]
        obtain ⟨v, hv⟩ := FinNFA.tupleEnc_surj hMpos (hubound u[t] (List.getElem_mem _))
        rw [← hv]
        congr 1; funext i; apply Fin.ext; exact FinNFA.coordOf_tupleEnc v i
    have hU01 : U.map (fun v => (v 0, v 1)) ∈ D.relLang₂ R₁ := by
      rw [h₁]
      have : (U.map (fun v => (v 0, v 1))).map (fun p => (e p.1).val + M * (e p.2).val) =
          u.map (FinNFA.reindexCode M [0, 1]) := by
        rw [← hU_enc]
        simp only [List.map_map, Function.comp_def, h01]
      rwa [this]
    have hU12 : U.map (fun v => (v 1, v 2)) ∈ D.relLang₂ R₂ := by
      rw [h₂]
      have : (U.map (fun v => (v 1, v 2))).map (fun p => (e p.1).val + M * (e p.2).val) =
          u.map (FinNFA.reindexCode M [1, 2]) := by
        rw [← hU_enc]
        simp only [List.map_map, Function.comp_def, h12]
      rwa [this]
    have hpair_eq : ∀ (a₁ b₁ a₂ b₂ : IndepSet D),
        (e a₁).val + M * (e b₁).val = (e a₂).val + M * (e b₂).val → a₁ = a₂ ∧ b₁ = b₂ := by
      intro a₁ b₁ a₂ b₂ heq
      have h1 : FinNFA.tupleEnc ![e a₁, e b₁] = FinNFA.tupleEnc ![e a₂, e b₂] := by
        simpa [FinNFA.tupleEnc_fin2] using heq
      have h2 := FinNFA.tupleEnc_inj h1
      exact ⟨e.injective (congrFun h2 0), e.injective (congrFun h2 1)⟩
    have hlen_u : u.length = W.length + m := by
      have := congrArg List.length hmap; simpa using this
    have hU02_eq : U.map (fun v => (v 0, v 2)) =
        W ++ List.replicate m (IndepSet.empty D, IndepSet.empty D) := by
      apply List.ext_getElem
      · simp [U, hlen_u]
      · intro t ht1 ht2
        have htu : t < u.length := by simpa [U] using ht1
        have hmt_opt := congrArg (·[t]?) hmap
        rw [List.getElem?_eq_getElem (by simpa using htu),
          List.getElem?_eq_getElem (by simp [hlen_u] at htu ⊢; omega)] at hmt_opt
        have hmt := Option.some.inj hmt_opt
        have hct_opt := congrArg (·[t]?) hU_enc
        rw [List.getElem?_eq_getElem (by simpa [U] using htu),
          List.getElem?_eq_getElem htu] at hct_opt
        have hct : FinNFA.tupleEnc (fun j => e ((U[t]'(by simpa [U] using htu)) j)) = u[t]'htu := by
          simpa using Option.some.inj hct_opt
        rw [List.getElem_map, ← hct, h02] at hmt
        rw [List.getElem_map]
        by_cases ht : t < W.length
        · rw [List.getElem_append_left (by simpa using ht)] at hmt
          simp only [List.getElem_map] at hmt
          rw [List.getElem_append_left ht]
          obtain ⟨h0, h2⟩ := hpair_eq _ _ _ _ hmt
          exact Prod.ext h0 h2
        · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt ht),
            List.getElem_replicate] at hmt
          rw [List.getElem_append_right (Nat.le_of_not_lt ht), List.getElem_replicate]
          obtain ⟨h0, h2⟩ := hpair_eq _ _ _ _ hmt
          exact Prod.ext h0 h2
    have hU0 : U.map (fun v => v 0) = W.map Prod.fst ++ List.replicate m (IndepSet.empty D) := by
      have := congrArg (List.map Prod.fst) hU02_eq
      simpa [List.map_map, Function.comp_def, List.map_replicate] using this
    have hU2 : U.map (fun v => v 2) = W.map Prod.snd ++ List.replicate m (IndepSet.empty D) := by
      have := congrArg (List.map Prod.snd) hU02_eq
      simpa [List.map_map, Function.comp_def, List.map_replicate] using this
    obtain ⟨h0efnf, _, hr1⟩ := (mem_relLang₂ D).mp hU01
    obtain ⟨_, h2efnf, hr2⟩ := (mem_relLang₂ D).mp hU12
    simp only [List.map_map, Function.comp_def] at h0efnf hr1 h2efnf hr2
    have h0efnf' : D.IsEFNF ([] ++ W.map Prod.fst ++ List.replicate m (IndepSet.empty D)) := by
      simpa [hU0] using h0efnf
    have h2efnf' : D.IsEFNF ([] ++ W.map Prod.snd ++ List.replicate m (IndepSet.empty D)) := by
      simpa [hU2] using h2efnf
    refine ⟨h0efnf'.infix, h2efnf'.infix, D.evalFNF (U.map (fun v => v 1)), ?_, ?_⟩
    · rw [hU0, D.evalFNF_append_replicate_empty] at hr1
      exact hr1
    · rw [hU2, D.evalFNF_append_replicate_empty] at hr2
      exact hr2

/-- Effective `FinNFA` for a singleton unary language `{t}` via `constWordPadNFA`. -/
theorem acceptsRel₁_constWordPadNFA [DecidableEq α] [DecidableRel D.rel] {M : ℕ}
    (e : IndepSet D ≃ Fin M) (t : D.TraceMonoid) :
    D.AcceptsRel₁ e
      (FinNFA.constWordPadNFA (e (IndepSet.empty D)).val ((D.fnf t).map fun A => (e A).val))
      {t} := by
  rw [acceptsRel₁_iff]
  intro W
  rw [FinNFA.mem_accepts_constWordPadNFA, mem_relLang₁]
  simp only [Set.mem_singleton_iff]
  rw [D.isEFNF_and_evalFNF_eq_iff]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m, by simp [List.map_replicate]⟩
  · rintro ⟨m, hW⟩
    refine ⟨m, ?_⟩
    have hW' : W.map (fun A => (e A).val) =
        (D.fnf t ++ List.replicate m (IndepSet.empty D)).map (fun A => (e A).val) := by
      simpa [List.map_replicate] using hW
    exact List.map_injective_iff.mpr (fun _ _ h => e.injective (Fin.ext h)) hW'

/-- Effective `FinNFA` for `{(1, 1)}` via `onePairNFA`. -/
theorem acceptsRel₂_onePairNFA {M : ℕ} (e : IndepSet D ≃ Fin M) :
    D.AcceptsRel₂ e (FinNFA.onePairNFA M (e (IndepSet.empty D)).val) {(1, 1)} := by
  classical
  rw [acceptsRel₂_iff]
  intro W
  rw [FinNFA.mem_accepts_onePairNFA, mem_relLang₂]
  simp only [Set.mem_singleton_iff, Prod.mk.injEq, List.mem_map]
  have heq_empty : ∀ (p : IndepSet D × IndepSet D),
      (e p.1).val + M * (e p.2).val =
        (e (IndepSet.empty D)).val + M * (e (IndepSet.empty D)).val ↔
        p.1 = IndepSet.empty D ∧ p.2 = IndepSet.empty D := by
    intro p
    constructor
    · intro h
      have h1 : FinNFA.tupleEnc ![e p.1, e p.2] =
          FinNFA.tupleEnc ![e (IndepSet.empty D), e (IndepSet.empty D)] := by
        simpa [FinNFA.tupleEnc_fin2] using h
      have h2 := FinNFA.tupleEnc_inj h1
      exact ⟨e.injective (congrFun h2 0), e.injective (congrFun h2 1)⟩
    · rintro ⟨h1, h2⟩; rw [h1, h2]
  constructor
  · rintro ⟨h1, h2, he1, he2⟩
    obtain ⟨m1, hm1⟩ := (D.isEFNF_and_evalFNF_eq_iff).mp ⟨h1, he1⟩
    obtain ⟨m2, hm2⟩ := (D.isEFNF_and_evalFNF_eq_iff).mp ⟨h2, he2⟩
    have hfnf1 : D.fnf (1 : D.TraceMonoid) = [] := by
      have := D.fnf_evalFNF D.isFNF_nil
      simpa using this
    rw [hfnf1, List.nil_append] at hm1 hm2
    rintro _ ⟨p, hp, rfl⟩
    have hp1 : p.1 = IndepSet.empty D :=
      List.eq_of_mem_replicate (hm1 ▸ List.mem_map_of_mem hp)
    have hp2 : p.2 = IndepSet.empty D :=
      List.eq_of_mem_replicate (hm2 ▸ List.mem_map_of_mem hp)
    refine ⟨?_, (heq_empty p).mpr ⟨hp1, hp2⟩⟩
    have := FinNFA.tupleEnc_lt ![e p.1, e p.2]
    simpa [FinNFA.tupleEnc_fin2] using this
  · intro hall
    have h1 : W.map Prod.fst = List.replicate W.length (IndepSet.empty D) := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        rw [List.getElem_map, List.getElem_replicate]
        exact ((heq_empty _).mp (hall _ ⟨W[i]'(by simpa using hi), List.getElem_mem _, rfl⟩).2).1
    have h2 : W.map Prod.snd = List.replicate W.length (IndepSet.empty D) := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        rw [List.getElem_map, List.getElem_replicate]
        exact ((heq_empty _).mp (hall _ ⟨W[i]'(by simpa using hi), List.getElem_mem _, rfl⟩).2).2
    rw [h1, h2]
    refine ⟨by simpa using D.isEFNF_nil.append_replicate_empty W.length,
      by simpa using D.isEFNF_nil.append_replicate_empty W.length, ?_, ?_⟩
    · simpa using D.evalFNF_append_replicate_empty [] W.length
    · simpa using D.evalFNF_append_replicate_empty [] W.length

/-! ### High-Level `IsFNFAutomatic` Closure Theorems (`main.tex` lines 963–1007) -/

/-- Union of two fnf-automatic relations is fnf-automatic (`main.tex` lines 963–964). -/
theorem IsFNFAutomatic.union [Finite α] {k : ℕ} {R₁ R₂ : Set (Fin k → D.TraceMonoid)}
    (h₁ : D.IsFNFAutomatic R₁) (h₂ : D.IsFNFAutomatic R₂) :
    D.IsFNFAutomatic (R₁ ∪ R₂) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let e := Fintype.equivFin (IndepSet D)
  obtain ⟨A₁, hA₁⟩ := D.exists_finNFA_of_isFNFAutomatic e h₁
  obtain ⟨A₂, hA₂⟩ := D.exists_finNFA_of_isFNFAutomatic e h₂
  exact (hA₁.union D hA₂).isFNFAutomatic

/-- Intersection of two fnf-automatic relations is fnf-automatic (`main.tex` lines 963–964). -/
theorem IsFNFAutomatic.inter [Finite α] {k : ℕ} {R₁ R₂ : Set (Fin k → D.TraceMonoid)}
    (h₁ : D.IsFNFAutomatic R₁) (h₂ : D.IsFNFAutomatic R₂) :
    D.IsFNFAutomatic (R₁ ∩ R₂) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let e := Fintype.equivFin (IndepSet D)
  obtain ⟨A₁, hA₁⟩ := D.exists_finNFA_of_isFNFAutomatic e h₁
  obtain ⟨A₂, hA₂⟩ := D.exists_finNFA_of_isFNFAutomatic e h₂
  exact (hA₁.inter D hA₂).isFNFAutomatic

/-- Complement of an fnf-automatic relation is fnf-automatic (`main.tex` lines 964–965). -/
theorem IsFNFAutomatic.compl [Finite α] {k : ℕ} {R : Set (Fin k → D.TraceMonoid)}
    (h : D.IsFNFAutomatic R) : D.IsFNFAutomatic Rᶜ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let e := Fintype.equivFin (IndepSet D)
  obtain ⟨A, hA⟩ := D.exists_finNFA_of_isFNFAutomatic e h
  exact (hA.compl D).isFNFAutomatic

/-- Inversion `ℜ⁻¹ = {(x_k, ..., x_1) | (x_1, ..., x_k) ∈ ℜ}` of an fnf-automatic relation is
fnf-automatic (`main.tex` lines 965–966). -/
theorem IsFNFAutomatic.inv [Finite α] {k : ℕ} {R : Set (Fin k → D.TraceMonoid)}
    (h : D.IsFNFAutomatic R) : D.IsFNFAutomatic {x | (fun i => x i.rev) ∈ R} := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let e := Fintype.equivFin (IndepSet D)
  obtain ⟨A, hA⟩ := D.exists_finNFA_of_isFNFAutomatic e h
  exact (hA.inv D).isFNFAutomatic

/-- Projection of a `(k + 1)`-ary fnf-automatic relation onto its first `k` coordinates is
fnf-automatic (`main.tex` line 1279). -/
theorem IsFNFAutomatic.projLast [Finite α] {k : ℕ} {R : Set (Fin (k + 1) → D.TraceMonoid)}
    (h : D.IsFNFAutomatic R) :
    D.IsFNFAutomatic {x : Fin k → D.TraceMonoid | ∃ y : D.TraceMonoid, Fin.snoc x y ∈ R} := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let e := Fintype.equivFin (IndepSet D)
  obtain ⟨A, hA⟩ := D.exists_finNFA_of_isFNFAutomatic e h
  exact (hA.projLast D).isFNFAutomatic

/-- Composition Lemma (`main.tex` lines 970–1007): if `ℜ₁` and `ℜ₂` are binary fnf-automatic
relations, then `ℜ₁ ∘ ℜ₂` is fnf-automatic. -/
theorem isFNFAutomatic_comp [Finite α] {R₁ R₂ : Set (D.TraceMonoid × D.TraceMonoid)}
    (h₁ : D.IsFNFAutomatic (D.binaryRel R₁)) (h₂ : D.IsFNFAutomatic (D.binaryRel R₂)) :
    D.IsFNFAutomatic (D.binaryRel (D.relComp R₁ R₂)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let e := Fintype.equivFin (IndepSet D)
  obtain ⟨A₁, hA₁⟩ := D.exists_finNFA_of_isFNFAutomatic e h₁
  obtain ⟨A₂, hA₂⟩ := D.exists_finNFA_of_isFNFAutomatic e h₂
  exact (AcceptsRel₂.comp D hA₁ hA₂).isFNFAutomatic

end DependenceAlphabet

end Papers.arxiv_2507_15733
