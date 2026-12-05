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

public import Papers.arxiv_2507_15733.FOSyntax

/-!
# Section 5: Effective Automatic Theory Evaluator for `𝒮(𝒫)` and `ConfGraph(𝒫)`

This module implements the effective `FinNFA` formula evaluator `FinTPDS.evalTraceFOFormulaNFA`
and sentence decision procedures `FinTPDS.decideTraceFOSentence*` and
`FinTPDS.decideConfFOSentence*`, proving the soundness and completeness of first-order model
checking on automatic presentations (`[Hod82]`, `[KhoN95, Cor. 4.2]`, `[BluG04, Thm. 2.1]`) for
Section 5 of Dietrich Kuske, *The theory of reachability in trace-pushdown systems*
(`arXiv:2507.15733`, `main.tex`, lines 1494–1543).
-/

public section

namespace Papers.arxiv_2507_15733

/-! ### Effective `FinNFA` Term Substitution and Multi-Track Projection -/

namespace FinNFA

/-- Iteratively project away the last `r` coordinates, mapping an `(n + r)`-track NFA to an
`n`-track NFA. -/
@[expose] def projLastMany (M emptyIdx n : ℕ) : ℕ → FinNFA → FinNFA
  | 0, A => A
  | r + 1, A => projLastMany M emptyIdx n r (projLastNFA M (n + r) emptyIdx A)

theorem projLastMany_zero (M emptyIdx n : ℕ) (A : FinNFA) :
    projLastMany M emptyIdx n 0 A = A := rfl

theorem projLastMany_succ (M emptyIdx n r : ℕ) (A : FinNFA) :
    projLastMany M emptyIdx n (r + 1) A =
      projLastMany M emptyIdx n r (projLastNFA M (n + r) emptyIdx A) := rfl

/-- Effective 1-track `FinNFA` accepting `unaryRel {[w]}` in extended Foata normal form. -/
@[expose] def constTraceNFA (S M emptyIdx : ℕ) (dep efnfStep : ℕ → ℕ → Bool)
    (indepMask maskToIdx : ℕ → ℕ) (w : List ℕ) : FinNFA :=
  recToFNFNFA S M emptyIdx dep efnfStep indepMask maskToIdx (traceWordNFA S dep w)

/-- Substitute `r = args.length` terms into an `r`-ary relation `FinNFA` `A_R`, yielding an `n`-ary
`FinNFA` accepting `{xs : Fin n → 𝕄 | (fun j => args[j].eval xs) ∈ R}`. -/
@[expose] def applyTermsNFA (S M emptyIdx : ℕ) (dep efnfStep : ℕ → ℕ → Bool)
    (indepMask maskToIdx : ℕ → ℕ) (n : ℕ) (args : List TraceFOTerm) (A_R : FinNFA) : FinNFA :=
  let r := args.length
  let tot := n + r
  let lifted := liftRelNFA M efnfStep tot ((List.range r).map (n + ·)) A_R
  let constrained :=
    (args.zipIdx).foldl
      (fun acc ⟨t, j⟩ =>
        let termNFA :=
          match t with
          | .var i => eqTrackNFA M efnfStep tot (n + j) i
          | .const w =>
            liftRelNFA M efnfStep tot [n + j]
              (constTraceNFA S M emptyIdx dep efnfStep indepMask maskToIdx w)
        acc.inter termNFA)
      lifted
  projLastMany M emptyIdx n r constrained

end FinNFA

namespace DependenceAlphabet

variable {α : Type*} (D : DependenceAlphabet α)

theorem acceptsRel_projLastMany {M n r : ℕ} {e : IndepSet D ≃ Fin M} {A : FinNFA}
    {R : Set (Fin (n + r) → D.TraceMonoid)} (h : D.AcceptsRel e A R) :
    D.AcceptsRel e (FinNFA.projLastMany M (e (IndepSet.empty D)).val n r A)
      {x : Fin n → D.TraceMonoid | ∃ y : Fin r → D.TraceMonoid, Fin.append x y ∈ R} := by
  induction r generalizing A with
  | zero =>
    have heq : {x : Fin n → D.TraceMonoid | ∃ y : Fin 0 → D.TraceMonoid, Fin.append x y ∈ R} = R :=
      by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨y, hy⟩
          have hfx : Fin.append x y = x := by
            funext i; exact Fin.append_left x y i
          exact hfx ▸ hy
        · intro hx
          refine ⟨Fin.elim0, ?_⟩
          have hfx : Fin.append x Fin.elim0 = x := by
            funext i; exact Fin.append_left x Fin.elim0 i
          exact hfx.symm ▸ hx
    rw [heq]
    exact h
  | succ r ih =>
    have hstep := h.projLast
    have hrec := ih hstep
    have heq :
        {x : Fin n → D.TraceMonoid |
          ∃ y : Fin r → D.TraceMonoid,
            Fin.append x y ∈ {z : Fin (n + r) → D.TraceMonoid |
              ∃ a : D.TraceMonoid, Fin.snoc z a ∈ R}} =
        {x : Fin n → D.TraceMonoid | ∃ y : Fin (r + 1) → D.TraceMonoid, Fin.append x y ∈ R} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      have hsnoc_app : ∀ (y : Fin r → D.TraceMonoid) (a : D.TraceMonoid),
          Fin.snoc (Fin.append x y) a = Fin.append x (Fin.snoc y a) := by
        intro y a
        funext i
        refine Fin.lastCases ?_ ?_ i
        · rw [Fin.snoc_last]
          have hlast : (Fin.last (n + r) : Fin (n + (r + 1))) = Fin.natAdd n (Fin.last r) :=
            Fin.ext rfl
          change a = Fin.append x (Fin.snoc y a) (Fin.last (n + r))
          rw [hlast, Fin.append_right, Fin.snoc_last]
        · intro j
          rw [Fin.snoc_castSucc]
          by_cases hj : j.val < n
          · have h1 : j = Fin.castAdd r ⟨j.val, hj⟩ := Fin.ext rfl
            have h2 : (j.castSucc : Fin (n + (r + 1))) = Fin.castAdd (r + 1) ⟨j.val, hj⟩ :=
              Fin.ext rfl
            rw [h2, Fin.append_left]
            exact (congrArg (Fin.append x y) h1).trans (Fin.append_left x y _)
          · have hjlt : j.val < n + r := j.isLt
            have hlt : j.val - n < r := by omega
            have h1 : j = Fin.natAdd n ⟨j.val - n, hlt⟩ := Fin.ext (by simp; omega)
            have h2 : (j.castSucc : Fin (n + (r + 1))) =
                Fin.natAdd n (Fin.castSucc ⟨j.val - n, hlt⟩) := Fin.ext (by simp; omega)
            rw [h2, Fin.append_right, Fin.snoc_castSucc]
            exact (congrArg (Fin.append x y) h1).trans (Fin.append_right x y _)
      constructor
      · rintro ⟨y, a, hy⟩
        exact ⟨Fin.snoc y a, hsnoc_app y a ▸ hy⟩
      · rintro ⟨y, hy⟩
        refine ⟨Fin.init y, y (Fin.last r), ?_⟩
        rw [hsnoc_app, Fin.snoc_init_self]
        exact hy
    exact heq ▸ hrec

end DependenceAlphabet

/-! ### Effective Formula Compiler and Decision Procedures -/

namespace FinTPDS

theorem acceptsRel₁_constTraceNFA (P : FinTPDS) {w : List ℕ} (hw : ∀ a ∈ w, a < P.numAlpha) :
    P.toDependenceAlphabet.AcceptsRel₁ P.equivIndepSet
      (FinNFA.constTraceNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
        P.indepMaskFn P.maskToIdxFn w)
      {match liftWord P.numAlpha w with
        | some w' => P.toDependenceAlphabet.toTrace w'
        | none => 1} := by
  let w' : List (Fin P.numAlpha) := w.attach.map fun ⟨a, ha⟩ => ⟨a, hw a ha⟩
  have hmap : w'.map Fin.val = w := by simp [w', List.map_map, Function.comp_def]
  have hlift : liftWord P.numAlpha w = some w' := liftWord_eq_some_iff.mpr hmap
  rw [hlift]
  have htr : P.toDependenceAlphabet.AcceptsTrace (Equiv.refl _)
      (FinNFA.traceWordNFA P.numAlpha P.depFn w) {P.toDependenceAlphabet.toTrace w'} := by
    rw [← P.depFn_eq, ← hmap]
    exact PushdownSystem.acceptsTrace_traceWordNFA (Equiv.refl _) w'
  have hrec := P.toDependenceAlphabet.acceptsRel₁_recToFNFNFA (Equiv.refl _) P.equivIndepSet htr
  rw [P.equivIndepSet_empty, P.depFn_eq, P.efnfStepFn_eq, P.indepMaskFn_eq, P.maskToIdxFn_eq]
    at hrec
  exact hrec

theorem acceptsRel_applyTermsNFA (P : FinTPDS) {n : ℕ} (args : List TraceFOTerm)
    (hargs : ∀ t ∈ args, t.Valid P.numAlpha n) {A_R : FinNFA}
    {R : Set (Fin args.length → P.toDependenceAlphabet.TraceMonoid)}
    (hR : P.toDependenceAlphabet.AcceptsRel P.equivIndepSet A_R R) :
    P.toDependenceAlphabet.AcceptsRel P.equivIndepSet
      (FinNFA.applyTermsNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
        P.indepMaskFn P.maskToIdxFn n args A_R)
      {xs : Fin n → P.toDependenceAlphabet.TraceMonoid |
        (fun j : Fin args.length => (args[j.val]'j.isLt).eval P xs) ∈ R} := by
  let D := P.toDependenceAlphabet
  let e := P.equivIndepSet
  let r := args.length
  let tot := n + r
  have hlifted : D.AcceptsRel e
      (FinNFA.liftRelNFA P.numIndepSets P.efnfStepFn tot ((List.range r).map (n + ·)) A_R)
      {z : Fin tot → D.TraceMonoid | (fun j : Fin r => z (Fin.natAdd n j)) ∈ R} := by
    have hl := hR.lift (f := fun j : Fin r => Fin.natAdd n j)
    have hlist :
        List.ofFn (fun j : Fin r => (Fin.natAdd n j).val) = (List.range r).map (n + ·) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _; simp
    rw [hlist, P.efnfStepFn_eq] at hl
    exact hl
  let stepNFA (p : TraceFOTerm × ℕ) : FinNFA :=
    match p.1 with
    | .var i => FinNFA.eqTrackNFA P.numIndepSets P.efnfStepFn tot (n + p.2) i
    | .const w =>
      FinNFA.liftRelNFA P.numIndepSets P.efnfStepFn tot [n + p.2]
        (FinNFA.constTraceNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
          P.indepMaskFn P.maskToIdxFn w)
  have hstep : ∀ (p : TraceFOTerm × ℕ) (hp : p ∈ args.zipIdx),
      ∃ hj : p.2 < r,
        D.AcceptsRel e (stepNFA p)
          {z : Fin tot → D.TraceMonoid |
            z (Fin.natAdd n ⟨p.2, hj⟩) = p.1.eval P (fun i => z (Fin.castAdd r i))} := by
    rintro ⟨t, j⟩ hp
    have hj : j < r := by
      have := List.mem_zipIdx hp; omega
    have hmem : t ∈ args := by
      have hget := List.mem_zipIdx hp
      have h1 : args[j]? = some t := by
        simpa using (List.getElem?_eq_getElem hj).trans (congrArg some hget.2.2.symm)
      exact List.mem_of_getElem? h1
    have ht : t.Valid P.numAlpha n := hargs t hmem
    refine ⟨hj, ?_⟩
    cases t with
    | var i =>
      have hi : i < n := ht
      have heq := D.acceptsRel_eqTrackNFA e (Fin.natAdd n ⟨j, hj⟩) (Fin.castAdd r ⟨i, hi⟩)
      rw [P.efnfStepFn_eq] at heq
      simpa [stepNFA, TraceFOTerm.eval_var, hi] using heq
    | const w =>
      have hc := P.acceptsRel₁_constTraceNFA ht
      rw [DependenceAlphabet.acceptsRel₁_def] at hc
      have hl := hc.lift (f := fun _ : Fin 1 => Fin.natAdd n ⟨j, hj⟩)
      rw [P.efnfStepFn_eq] at hl
      have hlist : List.ofFn (fun _ : Fin 1 => (Fin.natAdd n ⟨j, hj⟩).val) = [n + j] := rfl
      rw [hlist] at hl
      have hset :
          {x : Fin tot → D.TraceMonoid |
            (fun _ : Fin 1 => x (Fin.natAdd n ⟨j, hj⟩)) ∈
              D.unaryRel {match liftWord P.numAlpha w with
                | some w' => D.toTrace w'
                | none => 1}} =
          {z : Fin tot → D.TraceMonoid |
            z (Fin.natAdd n ⟨j, hj⟩) =
              (TraceFOTerm.const w).eval P (fun i => z (Fin.castAdd r i))} := by
        ext z
        simp only [Set.mem_ofPred_eq, DependenceAlphabet.mem_unaryRel, Set.mem_singleton_iff,
          TraceFOTerm.eval_const, D]
        rfl
      exact hset ▸ hl
  have hfold : ∀ (l : List (TraceFOTerm × ℕ)), (∀ p ∈ l, p ∈ args.zipIdx) →
      ∀ (acc : FinNFA) (S₀ : Set (Fin tot → D.TraceMonoid)),
        D.AcceptsRel e acc S₀ →
        D.AcceptsRel e (l.foldl (fun a p => a.inter (stepNFA p)) acc)
          (S₀ ∩ {z : Fin tot → D.TraceMonoid |
            ∀ p ∈ l, ∃ hj : p.2 < r,
              z (Fin.natAdd n ⟨p.2, hj⟩) = p.1.eval P (fun i => z (Fin.castAdd r i))}) := by
    intro l
    induction l with
    | nil =>
      intro _ acc S₀ hacc
      simpa using hacc
    | cons p rest ih =>
      intro hsub acc S₀ hacc
      obtain ⟨hj, hpA⟩ := hstep p (hsub p List.mem_cons_self)
      have hnext := DependenceAlphabet.AcceptsRel.inter D hacc hpA
      have hrec := ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) _ _ hnext
      have heq :
          (S₀ ∩ {z : Fin tot → D.TraceMonoid |
              z (Fin.natAdd n ⟨p.2, hj⟩) = p.1.eval P (fun i => z (Fin.castAdd r i))}) ∩
            {z : Fin tot → D.TraceMonoid |
              ∀ q ∈ rest, ∃ hq : q.2 < r,
                z (Fin.natAdd n ⟨q.2, hq⟩) = q.1.eval P (fun i => z (Fin.castAdd r i))} =
          S₀ ∩ {z : Fin tot → D.TraceMonoid |
            ∀ q ∈ p :: rest, ∃ hq : q.2 < r,
              z (Fin.natAdd n ⟨q.2, hq⟩) = q.1.eval P (fun i => z (Fin.castAdd r i))} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, ⟨hj, h2⟩, h3⟩,
          fun ⟨h1, ⟨_, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq] at hrec
      exact hrec
  have hcon := hfold args.zipIdx (fun _ h => h) _ _ hlifted
  have hproj := D.acceptsRel_projLastMany hcon
  rw [P.equivIndepSet_empty] at hproj
  have heq :
      {xs : Fin n → D.TraceMonoid |
        ∃ y : Fin r → D.TraceMonoid,
          Fin.append xs y ∈
            ({z : Fin tot → D.TraceMonoid | (fun j : Fin r => z (Fin.natAdd n j)) ∈ R} ∩
              {z : Fin tot → D.TraceMonoid |
                ∀ p ∈ args.zipIdx, ∃ hj : p.2 < r,
                  z (Fin.natAdd n ⟨p.2, hj⟩) = p.1.eval P (fun i => z (Fin.castAdd r i))})} =
      {xs : Fin n → D.TraceMonoid |
        (fun j : Fin r => (args[j.val]'j.isLt).eval P xs) ∈ R} := by
    ext xs
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨y, hyR, hyEq⟩
      have hyeq : (fun j : Fin r => Fin.append xs y (Fin.natAdd n j)) =
          (fun j : Fin r => (args[j.val]'j.isLt).eval P xs) := by
        funext j
        have hmem : (args[j.val]'j.isLt, j.val) ∈ args.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]
          simp [List.getElem?_eq_getElem j.isLt]
        obtain ⟨_, heqj⟩ := hyEq _ hmem
        have hcast : (fun i : Fin n => Fin.append xs y (Fin.castAdd r i)) = xs := by
          funext i; exact Fin.append_left xs y i
        simpa [hcast] using heqj
      exact hyeq ▸ hyR
    · intro hxs
      refine ⟨fun j : Fin r => (args[j.val]'j.isLt).eval P xs, ?_, ?_⟩
      · have hright : (fun j : Fin r =>
            Fin.append xs (fun j : Fin r => (args[j.val]'j.isLt).eval P xs) (Fin.natAdd n j)) =
            (fun j : Fin r => (args[j.val]'j.isLt).eval P xs) := by
          funext j; exact Fin.append_right xs _ j
        change (fun j : Fin r =>
          Fin.append xs (fun j : Fin r => (args[j.val]'j.isLt).eval P xs) (Fin.natAdd n j)) ∈ R
        rwa [hright]
      · rintro ⟨t, j⟩ hp
        have hinfo := List.mem_zipIdx hp
        have hj : j < r := by omega
        refine ⟨hj, ?_⟩
        have ht : args[j]'hj = t := by simpa using hinfo.2.2.symm
        have hcast : (fun i : Fin n =>
            Fin.append xs (fun k : Fin r => (args[k.val]'k.isLt).eval P xs)
              (Fin.castAdd r i)) = xs := by
          funext i; exact Fin.append_left xs _ i
        rw [Fin.append_right, hcast, ht]
  rw [heq] at hproj
  exact hproj

/-- Effective `FinNFA` compiler for `TraceFOFormula` over `𝒮(𝒫)` with optional extra relation NFAs
`extraNFAs`. -/
@[expose] def evalTraceFOFormulaNFA (P : FinTPDS) (extraNFAs : List (ℕ × FinNFA)) :
    ℕ → TraceFOFormula → FinNFA
  | _, .falsum => FinNFA.empty
  | n, .equal t₁ t₂ =>
    FinNFA.applyTermsNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
      P.indepMaskFn P.maskToIdxFn n [t₁, t₂] (FinNFA.idRelNFA P.numIndepSets P.efnfStepFn)
  | n, .step p q t₁ t₂ =>
    FinNFA.applyTermsNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
      P.indepMaskFn P.maskToIdxFn n [t₁, t₂]
      (FinNFA.stepRelNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
        P.indepMaskFn P.maskToIdxFn P.validTrans p q)
  | n, .reach p q t₁ t₂ =>
    FinNFA.applyTermsNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
      P.indepMaskFn P.maskToIdxFn n [t₁, t₂] (P.reachRelNFA p q)
  | n, .extra id args =>
    FinNFA.applyTermsNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
      P.indepMaskFn P.maskToIdxFn n args (extraNFAs.getD id (0, FinNFA.empty)).2
  | n, .imp φ ψ =>
    (FinNFA.complRelNFA P.numIndepSets P.efnfStepFn n
      (evalTraceFOFormulaNFA P extraNFAs n φ)).union
      (evalTraceFOFormulaNFA P extraNFAs n ψ)
  | n, .all φ =>
    FinNFA.complRelNFA P.numIndepSets P.efnfStepFn n
      (FinNFA.projLastNFA P.numIndepSets n 0
        (FinNFA.complRelNFA P.numIndepSets P.efnfStepFn (n + 1)
          (evalTraceFOFormulaNFA P extraNFAs (n + 1) φ)))

theorem evalTraceFOFormulaNFA_falsum (P : FinTPDS) (extraNFAs : List (ℕ × FinNFA)) (n : ℕ) :
    P.evalTraceFOFormulaNFA extraNFAs n .falsum = FinNFA.empty := rfl

theorem evalTraceFOFormulaNFA_equal (P : FinTPDS) (extraNFAs : List (ℕ × FinNFA)) (n : ℕ)
    (t₁ t₂ : TraceFOTerm) :
    P.evalTraceFOFormulaNFA extraNFAs n (.equal t₁ t₂) =
      FinNFA.applyTermsNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
        P.indepMaskFn P.maskToIdxFn n [t₁, t₂] (FinNFA.idRelNFA P.numIndepSets P.efnfStepFn) := rfl

theorem evalTraceFOFormulaNFA_step (P : FinTPDS) (extraNFAs : List (ℕ × FinNFA)) (n p q : ℕ)
    (t₁ t₂ : TraceFOTerm) :
    P.evalTraceFOFormulaNFA extraNFAs n (.step p q t₁ t₂) =
      FinNFA.applyTermsNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
        P.indepMaskFn P.maskToIdxFn n [t₁, t₂]
        (FinNFA.stepRelNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
          P.indepMaskFn P.maskToIdxFn P.validTrans p q) := rfl

theorem evalTraceFOFormulaNFA_reach (P : FinTPDS) (extraNFAs : List (ℕ × FinNFA)) (n p q : ℕ)
    (t₁ t₂ : TraceFOTerm) :
    P.evalTraceFOFormulaNFA extraNFAs n (.reach p q t₁ t₂) =
      FinNFA.applyTermsNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
        P.indepMaskFn P.maskToIdxFn n [t₁, t₂] (P.reachRelNFA p q) := rfl

theorem evalTraceFOFormulaNFA_extra (P : FinTPDS) (extraNFAs : List (ℕ × FinNFA)) (n id : ℕ)
    (args : List TraceFOTerm) :
    P.evalTraceFOFormulaNFA extraNFAs n (.extra id args) =
      FinNFA.applyTermsNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
        P.indepMaskFn P.maskToIdxFn n args (extraNFAs.getD id (0, FinNFA.empty)).2 := rfl

theorem evalTraceFOFormulaNFA_imp (P : FinTPDS) (extraNFAs : List (ℕ × FinNFA)) (n : ℕ)
    (φ ψ : TraceFOFormula) :
    P.evalTraceFOFormulaNFA extraNFAs n (.imp φ ψ) =
      (FinNFA.complRelNFA P.numIndepSets P.efnfStepFn n
        (P.evalTraceFOFormulaNFA extraNFAs n φ)).union
        (P.evalTraceFOFormulaNFA extraNFAs n ψ) := rfl

theorem evalTraceFOFormulaNFA_all (P : FinTPDS) (extraNFAs : List (ℕ × FinNFA)) (n : ℕ)
    (φ : TraceFOFormula) :
    P.evalTraceFOFormulaNFA extraNFAs n (.all φ) =
      FinNFA.complRelNFA P.numIndepSets P.efnfStepFn n
        (FinNFA.projLastNFA P.numIndepSets n 0
          (FinNFA.complRelNFA P.numIndepSets P.efnfStepFn (n + 1)
            (P.evalTraceFOFormulaNFA extraNFAs (n + 1) φ))) := rfl

/-- Specification that `extraNFAs` effectively accept the extra relations `extraRels`. -/
@[expose] def ExtraNFAsValid (P : FinTPDS) (extraNFAs : List (ℕ × FinNFA))
    (extraRels : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop) : Prop :=
  ∀ (id : ℕ) (hid : id < extraNFAs.length),
    P.toDependenceAlphabet.AcceptsRel P.equivIndepSet (extraNFAs[id]'hid).2
      {v : Fin (extraNFAs[id]'hid).1 → P.toDependenceAlphabet.TraceMonoid |
        extraRels id (List.ofFn v)}

/-- Master correctness theorem of the effective `FinNFA` formula evaluator (automatic structure
theory, `[Hod82]`, `[KhoN95, Cor. 4.2]`, `[BluG04, Thm. 2.1]`). -/
theorem acceptsRel_evalTraceFOFormulaNFA (P : FinTPDS) (hP : P.IsLoopConnectedTPDS)
    (extraNFAs : List (ℕ × FinNFA))
    (extraRels : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop)
    (hextra : P.ExtraNFAsValid extraNFAs extraRels) :
    ∀ {n : ℕ} (φ : TraceFOFormula),
      φ.Valid P.numStates P.numAlpha (extraNFAs.map Prod.fst) n →
      P.toDependenceAlphabet.AcceptsRel P.equivIndepSet
        (P.evalTraceFOFormulaNFA extraNFAs n φ)
        {xs : Fin n → P.toDependenceAlphabet.TraceMonoid | φ.Realize P extraRels xs}
  | n, .falsum, _ => by
    have heq : {xs : Fin n → P.toDependenceAlphabet.TraceMonoid |
        TraceFOFormula.falsum.Realize P extraRels xs} = ∅ := by
      ext xs; simp [TraceFOFormula.realize_falsum]
    rw [evalTraceFOFormulaNFA, heq]
    exact P.toDependenceAlphabet.acceptsRel_empty P.equivIndepSet
  | n, .equal t₁ t₂, ⟨h1, h2⟩ => by
    have hid := P.toDependenceAlphabet.acceptsRel₂_idRelNFA P.equivIndepSet
    rw [P.efnfStepFn_eq, DependenceAlphabet.acceptsRel₂_def] at hid
    have happ := P.acceptsRel_applyTermsNFA (args := [t₁, t₂])
      (fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> assumption)
      hid
    have heq :
        {xs : Fin n → P.toDependenceAlphabet.TraceMonoid |
          (fun j : Fin 2 => ([t₁, t₂][j.val]'j.isLt).eval P xs) ∈
            P.toDependenceAlphabet.binaryRel {p | p.1 = p.2}} =
        {xs | (TraceFOFormula.equal t₁ t₂).Realize P extraRels xs} := by
      ext xs
      simp [DependenceAlphabet.mem_binaryRel, TraceFOFormula.realize_equal]
    exact heq ▸ happ
  | n, .step p q t₁ t₂, ⟨hp, hq, h1, h2⟩ => by
    have hst := P.toPushdownSystem.acceptsRel₂_stepRelNFA (Equiv.refl _) (Equiv.refl _)
      P.equivIndepSet P.transMatches_validTrans ⟨p, hp⟩ ⟨q, hq⟩
    change P.toDependenceAlphabet.AcceptsRel₂ P.equivIndepSet
        (FinNFA.stepRelNFA P.numAlpha P.numIndepSets
          (P.equivIndepSet (DependenceAlphabet.IndepSet.empty P.toDependenceAlphabet)).val
          (P.toDependenceAlphabet.depFn (Equiv.refl _))
          (P.toDependenceAlphabet.efnfStepFn P.equivIndepSet)
          (P.toDependenceAlphabet.indepMaskFn (Equiv.refl _) P.equivIndepSet)
          (P.toDependenceAlphabet.maskToIdxFn (Equiv.refl _) P.equivIndepSet)
          P.validTrans p q)
        (P.toPushdownSystem.stepRel ⟨p, hp⟩ ⟨q, hq⟩) at hst
    rw [P.equivIndepSet_empty, P.depFn_eq, P.efnfStepFn_eq, P.indepMaskFn_eq, P.maskToIdxFn_eq]
      at hst
    have hst' : P.toDependenceAlphabet.AcceptsRel P.equivIndepSet
        (FinNFA.stepRelNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
          P.indepMaskFn P.maskToIdxFn P.validTrans p q)
        (P.toDependenceAlphabet.binaryRel (P.toPushdownSystem.stepRel ⟨p, hp⟩ ⟨q, hq⟩)) :=
      (DependenceAlphabet.acceptsRel₂_def P.toDependenceAlphabet).mp hst
    have happ := P.acceptsRel_applyTermsNFA (args := [t₁, t₂])
      (fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> assumption)
      hst'
    have heq :
        {xs : Fin n → P.toDependenceAlphabet.TraceMonoid |
          (fun j : Fin 2 => ([t₁, t₂][j.val]'j.isLt).eval P xs) ∈
            P.toDependenceAlphabet.binaryRel (P.toPushdownSystem.stepRel ⟨p, hp⟩ ⟨q, hq⟩)} =
        {xs | (TraceFOFormula.step p q t₁ t₂).Realize P extraRels xs} := by
      ext xs
      simp only [Set.mem_ofPred_eq, TraceFOFormula.realize_step, hp, hq, exists_true_left]
      exact DependenceAlphabet.mem_binaryRel P.toDependenceAlphabet
    exact heq ▸ happ
  | n, .reach p q t₁ t₂, ⟨hp, hq, h1, h2⟩ => by
    have hr := P.acceptsRel₂_reachRelNFA hP ⟨p, hp⟩ ⟨q, hq⟩
    have hr' : P.toDependenceAlphabet.AcceptsRel P.equivIndepSet (P.reachRelNFA p q)
        (P.toDependenceAlphabet.binaryRel (P.toPushdownSystem.reachRel ⟨p, hp⟩ ⟨q, hq⟩)) :=
      (DependenceAlphabet.acceptsRel₂_def P.toDependenceAlphabet).mp hr
    have happ := P.acceptsRel_applyTermsNFA (args := [t₁, t₂])
      (fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> assumption)
      hr'
    have heq :
        {xs : Fin n → P.toDependenceAlphabet.TraceMonoid |
          (fun j : Fin 2 => ([t₁, t₂][j.val]'j.isLt).eval P xs) ∈
            P.toDependenceAlphabet.binaryRel (P.toPushdownSystem.reachRel ⟨p, hp⟩ ⟨q, hq⟩)} =
        {xs | (TraceFOFormula.reach p q t₁ t₂).Realize P extraRels xs} := by
      ext xs
      simp only [Set.mem_ofPred_eq, TraceFOFormula.realize_reach, hp, hq, exists_true_left]
      exact DependenceAlphabet.mem_binaryRel P.toDependenceAlphabet
    exact heq ▸ happ
  | n, .extra id args, ⟨hid, hlen, hargs⟩ => by
    have hid' : id < extraNFAs.length := by simpa using hid
    have hlen' : args.length = (extraNFAs[id]'hid').1 := by simpa using hlen
    have hget : (extraNFAs.getD id (0, FinNFA.empty)).2 = (extraNFAs[id]'hid').2 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid']
    have hA : P.toDependenceAlphabet.AcceptsRel P.equivIndepSet (extraNFAs[id]'hid').2
        {v : Fin args.length → P.toDependenceAlphabet.TraceMonoid |
          extraRels id (List.ofFn v)} := by
      have hx := hextra id hid'
      generalize (extraNFAs[id]'hid').1 = k at hx hlen'
      subst hlen'
      exact hx
    have happ := P.acceptsRel_applyTermsNFA (args := args) hargs hA
    have heq :
        {xs : Fin n → P.toDependenceAlphabet.TraceMonoid |
          (fun j : Fin args.length => (args[j.val]'j.isLt).eval P xs) ∈
            {v : Fin args.length → P.toDependenceAlphabet.TraceMonoid |
              extraRels id (List.ofFn v)}} =
        {xs | (TraceFOFormula.extra id args).Realize P extraRels xs} := by
      ext xs
      simp only [Set.mem_ofPred_eq, TraceFOFormula.realize_extra]
      have hofFn : List.ofFn (fun j : Fin args.length => (args[j.val]'j.isLt).eval P xs) =
          args.map (TraceFOTerm.eval P xs) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 _; simp
      rw [hofFn]
    rw [evalTraceFOFormulaNFA, hget]
    exact heq ▸ happ
  | n, .imp φ ψ, ⟨hφ, hψ⟩ => by
    have ihφ := P.acceptsRel_evalTraceFOFormulaNFA hP extraNFAs extraRels hextra φ hφ
    have ihψ := P.acceptsRel_evalTraceFOFormulaNFA hP extraNFAs extraRels hextra ψ hψ
    have hcomp := ihφ.compl
    rw [P.efnfStepFn_eq] at hcomp
    have hunion := DependenceAlphabet.AcceptsRel.union P.toDependenceAlphabet hcomp ihψ
    have heq :
        {xs : Fin n → P.toDependenceAlphabet.TraceMonoid | φ.Realize P extraRels xs}ᶜ ∪
          {xs | ψ.Realize P extraRels xs} =
        {xs | (TraceFOFormula.imp φ ψ).Realize P extraRels xs} := by
      ext xs
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, TraceFOFormula.realize_imp]
      tauto
    rw [heq] at hunion
    exact hunion
  | n, .all φ, hφ => by
    have ih := P.acceptsRel_evalTraceFOFormulaNFA hP extraNFAs extraRels hextra φ hφ
    have hc1 := ih.compl
    have hp := hc1.projLast
    have hc2 := hp.compl
    rw [P.equivIndepSet_empty, P.efnfStepFn_eq] at hc2
    have heq :
        {xs : Fin n → P.toDependenceAlphabet.TraceMonoid |
          ∃ t, Fin.snoc xs t ∈ {ys | φ.Realize P extraRels ys}ᶜ}ᶜ =
        {xs | (TraceFOFormula.all φ).Realize P extraRels xs} := by
      ext xs
      simp [TraceFOFormula.realize_all]
    rw [heq] at hc2
    exact hc2

/-- Effective decision procedure for a `TraceFOFormula` sentence over `𝒮(𝒫)` with extra relation
NFAs `extraNFAs`. -/
@[expose] def decideTraceFOSentenceWithExtra (P : FinTPDS) (extraNFAs : List (ℕ × FinNFA))
    (φ : TraceFOFormula) : Bool :=
  (P.evalTraceFOFormulaNFA extraNFAs 0 φ).acceptsNil

/-- Effective decision procedure for a plain `TraceFOFormula` sentence over `𝒮(𝒫)`
(**Theorem `T-semi-main`**). -/
@[expose] def decideTraceFOSentence (P : FinTPDS) (φ : TraceFOFormula) : Bool :=
  P.decideTraceFOSentenceWithExtra [] φ

/-- Effective decision procedure for a `ConfFOFormula` sentence over `ConfGraph(𝒫)` with extra
relation mode `mode` and extra relation NFAs `extraNFAs`. -/
@[expose] def decideConfFOSentenceWithExtra (P : FinTPDS) (mode : ConfExtraMode)
    (extraNFAs : List (ℕ × FinNFA)) (φ : ConfFOFormula) : Bool :=
  P.decideTraceFOSentenceWithExtra extraNFAs (translateConfFOFormula P.numStates mode [] φ)

/-- Effective decision procedure for a plain `ConfFOFormula` sentence over `ConfGraph(𝒫)`
(**Theorem `T-main`**). -/
@[expose] def decideConfFOSentence (P : FinTPDS) (φ : ConfFOFormula) : Bool :=
  P.decideConfFOSentenceWithExtra .none [] φ

theorem decideTraceFOSentenceWithExtra_eq_true_iff (P : FinTPDS) (hP : P.IsLoopConnectedTPDS)
    (extraNFAs : List (ℕ × FinNFA))
    (extraRels : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop)
    (hextra : P.ExtraNFAsValid extraNFAs extraRels)
    (φ : TraceFOFormula) (hφ : φ.Valid P.numStates P.numAlpha (extraNFAs.map Prod.fst) 0) :
    P.decideTraceFOSentenceWithExtra extraNFAs φ = true ↔ φ.Realize P extraRels Fin.elim0 := by
  have hacc := P.acceptsRel_evalTraceFOFormulaNFA hP extraNFAs extraRels hextra φ hφ
  have hnil := (P.toDependenceAlphabet.acceptsRel_iff.mp hacc) []
  rw [decideTraceFOSentenceWithExtra, FinNFA.acceptsNil_eq_true]
  change [] ∈ (P.evalTraceFOFormulaNFA extraNFAs 0 φ).accepts ↔ _
  rw [← List.map_nil (f := fun v : Fin 0 → P.toDependenceAlphabet.IndepSet =>
      FinNFA.tupleEnc (fun i => P.equivIndepSet (v i))),
    ← hnil, DependenceAlphabet.mem_relLang]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, h⟩
    have heq : (fun _ : Fin 0 => (1 : P.toDependenceAlphabet.TraceMonoid)) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    simpa [heq] using h
  · intro h
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    have heq : (fun _ : Fin 0 => (1 : P.toDependenceAlphabet.TraceMonoid)) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    simpa [heq] using h

/-- Exact truth-value correctness of `decideTraceFOSentence` against Mathlib's
`FirstOrder.Language.Sentence` satisfaction in `𝒮(𝒫)`. -/
theorem decideTraceFOSentence_eq_true_iff (P : FinTPDS) (hP : P.IsLoopConnectedTPDS)
    (φ : TraceFOFormula) (hφ : φ.Valid P.numStates P.numAlpha [] 0) :
    P.decideTraceFOSentence φ = true ↔
      P.toPushdownSystem.D.TraceMonoid ⊨ φ.toBoundedFormula P hφ := by
  have h := P.decideTraceFOSentenceWithExtra_eq_true_iff hP [] (fun _ _ => False)
    (fun _ hid => absurd hid (Nat.not_lt_zero _)) φ hφ
  have hmod : (P.toPushdownSystem.D.TraceMonoid ⊨ φ.toBoundedFormula P hφ) ↔
      (φ.toBoundedFormula P hφ).Realize
        (Empty.elim : Empty → P.toPushdownSystem.D.TraceMonoid)
        (Fin.elim0 : Fin 0 → P.toPushdownSystem.D.TraceMonoid) := by
    change (φ.toBoundedFormula P hφ).Realize
      (default : Empty → P.toPushdownSystem.D.TraceMonoid)
      (default : Fin 0 → P.toPushdownSystem.D.TraceMonoid) ↔ _
    have h1 : (default : Empty → P.toPushdownSystem.D.TraceMonoid) = Empty.elim :=
      funext fun e => Empty.elim e
    have h2 : (default : Fin 0 → P.toPushdownSystem.D.TraceMonoid) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [h1, h2]
  rw [hmod, φ.realize_toBoundedFormula P hφ Fin.elim0]
  exact h

/-- Exact truth-value correctness of `decideConfFOSentenceWithExtra`. -/
theorem decideConfFOSentenceWithExtra_eq_true_iff (P : FinTPDS) (hP : P.IsLoopConnectedTPDS)
    (mode : ConfExtraMode) (extraNFAs : List (ℕ × FinNFA))
    (harities : extraNFAs.map Prod.fst = mode.traceArities P.numStates)
    (confExtra : List P.toPushdownSystem.Conf → Prop)
    (traceExtra : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop)
    (hextra : P.ExtraNFAsValid extraNFAs traceExtra)
    (hcompat : ConfExtraCompatible P mode confExtra traceExtra)
    (φ : ConfFOFormula) (hφ : φ.Valid P.numStates P.numAlpha mode.confArity 0) :
    P.decideConfFOSentenceWithExtra mode extraNFAs φ = true ↔
      φ.Realize P mode.confArity confExtra hφ Fin.elim0 := by
  have htr_valid :
      (translateConfFOFormula P.numStates mode [] φ).Valid P.numStates P.numAlpha
        (extraNFAs.map Prod.fst) 0 := by
    rw [harities]
    exact valid_translateConfFOFormula (qs := []) mode (fun _ h => nomatch h) hφ
  rw [decideConfFOSentenceWithExtra,
    P.decideTraceFOSentenceWithExtra_eq_true_iff hP extraNFAs traceExtra hextra _ htr_valid]
  have hrel := realize_translateConfFOFormula P mode confExtra traceExtra hcompat
    (qs := []) (fun _ h => nomatch h) hφ Fin.elim0
  exact hrel.symm.trans (iff_of_eq (congrArg
    (ConfFOFormula.Realize P mode.confArity confExtra φ hφ) (funext fun i => Fin.elim0 i)))

/-- Exact truth-value correctness of `decideConfFOSentence` against Mathlib's
`FirstOrder.Language.Sentence` satisfaction in `ConfGraph(𝒫)`. -/
theorem decideConfFOSentence_eq_true_iff (P : FinTPDS) (hP : P.IsLoopConnectedTPDS)
    (φ : ConfFOFormula) (hφ : φ.Valid P.numStates P.numAlpha none 0) :
    P.decideConfFOSentence φ = true ↔
      P.toPushdownSystem.Conf ⊨ φ.toBoundedFormula P hφ := by
  have h := P.decideConfFOSentenceWithExtra_eq_true_iff hP .none [] rfl
    (fun _ => False) (fun _ _ => False)
    (fun _ hid => absurd hid (Nat.not_lt_zero _)) trivial φ hφ
  have hmod : (P.toPushdownSystem.Conf ⊨ φ.toBoundedFormula P hφ) ↔
      (φ.toBoundedFormula P hφ).Realize
        (Empty.elim : Empty → P.toPushdownSystem.Conf)
        (Fin.elim0 : Fin 0 → P.toPushdownSystem.Conf) := by
    change (φ.toBoundedFormula P hφ).Realize
      (default : Empty → P.toPushdownSystem.Conf)
      (default : Fin 0 → P.toPushdownSystem.Conf) ↔ _
    have h1 : (default : Empty → P.toPushdownSystem.Conf) = Empty.elim :=
      funext fun e => Empty.elim e
    have h2 : (default : Fin 0 → P.toPushdownSystem.Conf) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [h1, h2]
  rw [hmod, φ.realize_toBoundedFormula P hφ Fin.elim0]
  exact h

end FinTPDS

end Papers.arxiv_2507_15733
