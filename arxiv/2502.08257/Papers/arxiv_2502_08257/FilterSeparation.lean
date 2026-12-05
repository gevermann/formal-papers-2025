module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Carrara, Michele Pra Baldi,
   "The external version of a subclassical logic", arXiv:2502.08257,
   https://arxiv.org/abs/2502.08257v1, DOI: https://doi.org/10.1017/s1755020325100993. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08257.Subclassical
public import PaperLib.Logic.AlgebraicLogic.Czelakowski

/-!
# Algebraic-Class Identities and Maximal-Filter Separation for Subclassical Logics

Reusable algebraic-class equation transfer, deductive-filter entailment helpers, pointwise
singleton algebraizability, and maximal-filter separation criteria for Assumption 1
(`HasQuasivarietyAlg`) over three-valued subclassical matrices, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), from Carrara–Pra Baldi (`arXiv:2502.08257v1`).

## Main declarations

- `eq_of_mem_algClass`, `algClass_eq_eval`, `semNeg_semNeg_of_algClass`, `filter_entails_fin`,
  `filter_entails₁`, `filter_entails₂`, `filter_eval₁`, `filter_eval₂`, `filter_eval₃`,
  `filter_hnor_sk`, `isOne`, `isNonZero`, `evalClass`, `realize_evalClass`.
- `isAlgebraizableWith_singleton_of_pointwise`, `hasQuasivarietyAlg_of_maximal_filter_sep`,
  `hor_iff_of_or_prime`, `mkClassicalHom`, `strictVal`, `paraVal`, `strictSepFun`,
  `hasQuasivarietyAlg_strict_sep`, `paraSepFun`, `hasQuasivarietyAlg_para_sep`.
-/

public section

universe u v uV w

namespace Papers.arxiv_2502_08257

open FirstOrder Language LogicalMatrix
open CategoryTheory (Bundled)

private lemma fin1_eq {α : Type*} (xs : Fin 1 → α) : ![xs 0] = xs :=
  funext fun i ↦ by rw [Fin.eq_zero i]; rfl

private lemma fin2_eq {α : Type*} (xs : Fin 2 → α) : ![xs 0, xs 1] = xs :=
  funext fun i ↦ Fin.cases rfl (fun j ↦ by rw [Fin.eq_zero j]; rfl) i

/-! ### 1. Algebraic-Class Identities and Deductive-Filter Entailments -/

/-- Any equation valid in `M` holds on `(M.logic Var).algClass` when `Var` is infinite. -/
theorem eq_of_mem_algClass {L : Language.{0, 0}} {M : L.LogicalMatrix.{0, 0, 0}}
    {Var : Type uV} [Infinite Var] {B : Bundled.{0} L.Structure}
    (hB : B ∈ (M.logic Var).algClass.{0, 0, uV, 0}) {n : ℕ}
    (t₁ t₂ : L.Term (Fin n)) (ht : ∀ w : Fin n → M, t₁.realize w = t₂.realize w)
    (p : Fin n → B) : t₁.realize p = t₂.realize p := by
  rw [VarSententialLogic.mem_algClass_iff_iInf_leibnizCong_eq_bot] at hB
  rw [← Congruence.bot_rel (L := L), ← hB, Congruence.iInf_rel]
  intro G; rw [Congruence.iInf_rel]; intro hG; rw [leibnizCong_rel]; intro m s q
  classical
  let emb := Infinite.natEmbedding Var
  let σ₁ : Fin (m + 1) → L.Term Var :=
    Fin.cases (t₁.relabel fun i ↦ emb i.1) (fun j ↦ Term.var (emb (n + j.1)))
  let σ₂ : Fin (m + 1) → L.Term Var :=
    Fin.cases (t₂.relabel fun i ↦ emb i.1) (fun j ↦ Term.var (emb (n + j.1)))
  let u₁ : L.Term Var := s.subst σ₁; let u₂ : L.Term Var := s.subst σ₂
  let v : Var → B := fun z ↦
    if h₁ : ∃ i : Fin n, z = emb i.1 then p h₁.choose
    else if h₂ : ∃ j : Fin m, z = emb (n + j.1) then q h₂.choose else t₁.realize p
  have hv₁ : ∀ i : Fin n, v (emb i.1) = p i := fun i ↦ by
    dsimp only [v]; split_ifs with h₁ h₂
    · exact congrArg p (Fin.ext (emb.injective h₁.choose_spec).symm)
    all_goals exact False.elim (h₁ ⟨i, rfl⟩)
  have hv₂ : ∀ j : Fin m, v (emb (n + j.1)) = q j := fun j ↦ by
    dsimp only [v]; split_ifs with h₁ h₂
    · have := emb.injective h₁.choose_spec; omega
    · have := emb.injective h₂.choose_spec; exact congrArg q (Fin.ext (by omega))
    · exact False.elim (h₂ ⟨j, rfl⟩)
  have hu_eq : ∀ w : Var → M, u₁.realize w = u₂.realize w := fun w ↦ by
    simp only [u₁, u₂, Term.realize_subst]; congr 1; funext k
    refine Fin.cases ?_ (fun _ ↦ rfl) k
    simp only [σ₁, σ₂, Fin.cases_zero, Term.realize_relabel]; exact ht (fun i ↦ w (emb i.1))
  have h12 : (M.logic Var).Entails {u₁} u₂ := by
    rw [LogicalMatrix.logic_entails, LogicalMatrix.entails_iff]; exact fun w hw ↦ by
      rw [← hu_eq w]; exact hw u₁ rfl
  have h21 : (M.logic Var).Entails {u₂} u₁ := by
    rw [LogicalMatrix.logic_entails, LogicalMatrix.entails_iff]; exact fun w hw ↦ by
      rw [hu_eq w]; exact hw u₂ rfl
  have hreal : ∀ (t : L.Term (Fin n)) (σ : Fin (m + 1) → L.Term Var),
      σ = Fin.cases (t.relabel fun i ↦ emb i.1) (fun j ↦ Term.var (emb (n + j.1))) →
      (s.subst σ).realize v = s.realize (Fin.cons (t.realize p) q) := fun t σ hσ ↦ by
    subst hσ; simp only [Term.realize_subst]; congr 1; funext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp only [Fin.cases_zero, Fin.cons_zero, Term.realize_relabel]
      exact congrArg t.realize (funext hv₁)
    · simp only [Fin.cases_succ, Fin.cons_succ, Term.realize_var]; exact hv₂ j
  rw [← hreal t₁ σ₁ rfl, ← hreal t₂ σ₂ rfl]
  exact ⟨fun hu ↦ VarSententialLogic.isLogicFilter_iff.mp hG h12 v fun _ h ↦ h ▸ hu,
    fun hu ↦ VarSententialLogic.isLogicFilter_iff.mp hG h21 v fun _ h ↦ h ▸ hu⟩

/-- Realization of syntactic classical conjunction `classicalAnd`. -/
theorem realize_classicalAnd {Var : Type uV} {B : Type w} [classicalPropLang.Structure B]
    (φ ψ : classicalPropLang.Term Var) (v : Var → B) :
    (classicalAnd φ ψ).realize v = semAnd (LHom.id _) (φ.realize v) (ψ.realize v) :=
  realize_fragAnd (LHom.id _) φ ψ v

/-- Realization of syntactic classical disjunction `classicalOr`. -/
theorem realize_classicalOr {Var : Type uV} {B : Type w} [classicalPropLang.Structure B]
    (φ ψ : classicalPropLang.Term Var) (v : Var → B) :
    (classicalOr φ ψ).realize v = semOr (LHom.id _) (φ.realize v) (ψ.realize v) :=
  realize_fragOr (LHom.id _) φ ψ v

/-- Realization of syntactic classical negation `classicalNeg`. -/
theorem realize_classicalNeg {Var : Type uV} {B : Type w} [classicalPropLang.Structure B]
    (φ : classicalPropLang.Term Var) (v : Var → B) :
    (classicalNeg φ).realize v = semNeg (LHom.id _) (φ.realize v) :=
  realize_fragNeg (LHom.id _) φ v

/-- Finite matrix rules over `Fin n` are preserved by `(M.logic Var)`-filters (`Infinite Var`). -/
theorem filter_entails_fin {L : Language.{0, 0}} {M : L.LogicalMatrix.{0, 0, 0}}
    {Var : Type uV} [Infinite Var] {B : Type} [L.Structure B] {P : Set B}
    (hP : (M.logic Var).IsLogicFilter P) {n k : ℕ}
    (ps : Fin k → L.Term (Fin n)) (c : L.Term (Fin n))
    (hm : ∀ w : Fin n → M, (∀ i, (ps i).realize w ∈ M.designated) → c.realize w ∈ M.designated)
    (b : Fin n → B) (hb : ∀ i, (ps i).realize b ∈ P) : c.realize b ∈ P := by
  classical
  let emb := Infinite.natEmbedding Var; let rel : Fin n → Var := fun j ↦ emb j.1
  have hent : (M.logic Var).Entails
      (Set.range fun i ↦ (ps i).relabel rel) (c.relabel rel) := by
    rw [LogicalMatrix.logic_entails, LogicalMatrix.entails_iff]
    intro w hw; rw [Term.realize_relabel]
    exact hm (w ∘ rel) fun i ↦ by simpa [Term.realize_relabel] using hw _ ⟨i, rfl⟩
  let v : Var → B := fun z ↦ if hz : ∃ j : Fin n, z = emb j.1 then b hz.choose else c.realize b
  have hv_eq : v ∘ rel = b := funext fun j ↦ by
    change v (emb j.1) = b j; dsimp only [v]; split_ifs with hz
    · exact congrArg b (Fin.ext (emb.injective hz.choose_spec).symm)
    · exact False.elim (hz ⟨j, rfl⟩)
  rw [← (by rw [Term.realize_relabel, hv_eq] : (c.relabel rel).realize v = c.realize b)]
  refine VarSententialLogic.isLogicFilter_iff.mp hP hent v ?_
  rintro _ ⟨i, rfl⟩; rw [Term.realize_relabel, hv_eq]; exact hb i

/-- Single-premise two-variable matrix rule preservation on a deductive filter `P`. -/
theorem filter_entails₁ {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    {Var : Type uV} [Infinite Var] {B : Type} [classicalPropLang.Structure B] {P : Set B}
    (hP : (M.logic Var).IsLogicFilter P) (p q : classicalPropLang.Term (Fin 2))
    (hm : ∀ a b : M, p.realize ![a, b] ∈ M.designated → q.realize ![a, b] ∈ M.designated)
    {x y : B} (hp : p.realize ![x, y] ∈ P) : q.realize ![x, y] ∈ P :=
  filter_entails_fin hP ![p] q (fun w hw ↦ by
    simpa [fin2_eq w] using hm (w 0) (w 1) (by simpa [fin2_eq w] using hw 0)) ![x, y]
    fun i ↦ by rw [Fin.eq_zero i]; exact hp

/-- Two-premise two-variable matrix rule preservation on a deductive filter `P`. -/
theorem filter_entails₂ {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    {Var : Type uV} [Infinite Var] {B : Type} [classicalPropLang.Structure B] {P : Set B}
    (hP : (M.logic Var).IsLogicFilter P) (p₁ p₂ q : classicalPropLang.Term (Fin 2))
    (hm : ∀ a b : M, p₁.realize ![a, b] ∈ M.designated → p₂.realize ![a, b] ∈ M.designated →
      q.realize ![a, b] ∈ M.designated)
    {x y : B} (hp₁ : p₁.realize ![x, y] ∈ P) (hp₂ : p₂.realize ![x, y] ∈ P) :
    q.realize ![x, y] ∈ P :=
  filter_entails_fin hP ![p₁, p₂] q (fun w hw ↦ by
    simpa [fin2_eq w] using hm (w 0) (w 1) (by simpa [fin2_eq w] using hw 0)
      (by simpa [fin2_eq w] using hw 1)) ![x, y]
    fun i ↦ Fin.cases hp₁ (fun j ↦ by rw [Fin.eq_zero j]; exact hp₂) i

/-- Boolean indicator of `.one` (strict designated subset `{1}`) on `ThreeVal`. -/
@[expose] def isOne : ThreeVal → Bool | .one => true | _ => false

/-- Boolean indicator of non-`.zero` (paraconsistent designated subset `{1, ½}`) on `ThreeVal`. -/
@[expose] def isNonZero : ThreeVal → Bool | .zero => false | _ => true

/-- Evaluates a two-variable `classicalPropLang` term on `ThreeVal` given `fAnd` and `fOr`. -/
@[expose] def evalClass (fAnd fOr : ThreeVal → ThreeVal → ThreeVal) :
    classicalPropLang.Term (Fin 2) → ThreeVal → ThreeVal → ThreeVal
  | .var i, a, b => if i = 0 then a else b
  | .func .andSym ts, a, b =>
    fAnd (evalClass fAnd fOr (ts 0) a b) (evalClass fAnd fOr (ts 1) a b)
  | .func .orSym ts, a, b =>
    fOr (evalClass fAnd fOr (ts 0) a b) (evalClass fAnd fOr (ts 1) a b)
  | .func .negSym ts, a, b => (evalClass fAnd fOr (ts 0) a b).neg

/-- Realization of a two-variable `classicalPropLang` term under `e : ThreeVal ≃ C`. -/
theorem realize_evalClass {C : Type} [classicalPropLang.Structure C] (e : ThreeVal ≃ C)
    {fAnd fOr : ThreeVal → ThreeVal → ThreeVal}
    (hAnd : ∀ x y, semAnd (LHom.id _) (e x) (e y) = e (fAnd x y))
    (hOr : ∀ x y, semOr (LHom.id _) (e x) (e y) = e (fOr x y))
    (hNeg : ∀ x, semNeg (LHom.id _) (e x) = e x.neg)
    (t : classicalPropLang.Term (Fin 2)) (a b : ThreeVal) :
    t.realize ![e a, e b] = e (evalClass fAnd fOr t a b) := by
  induction t with
  | var i => fin_cases i <;> rfl
  | func f ts ih =>
    cases f with
    | andSym =>
      rw [Term.realize_func, ← fin2_eq (fun i ↦ (ts i).realize ![e a, e b])]
      change semAnd (LHom.id _) _ _ = _; rw [ih 0, ih 1, hAnd]; rfl
    | orSym =>
      rw [Term.realize_func, ← fin2_eq (fun i ↦ (ts i).realize ![e a, e b])]
      change semOr (LHom.id _) _ _ = _; rw [ih 0, ih 1, hOr]; rfl
    | negSym =>
      rw [Term.realize_func, ← fin1_eq (fun i ↦ (ts i).realize ![e a, e b])]
      change semNeg (LHom.id _) _ = _; rw [ih 0, hNeg]; rfl

/-- Single-premise deductive-filter inference verified by finite `ThreeVal` evaluation. -/
theorem filter_eval₁ {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    {Var : Type uV} [Infinite Var] {B : Type} [classicalPropLang.Structure B] {P : Set B}
    (hP : (M.logic Var).IsLogicFilter P) (e : ThreeVal ≃ M)
    {fAnd fOr : ThreeVal → ThreeVal → ThreeVal} {des : ThreeVal → Bool}
    (hAnd : ∀ x y, semAnd (LHom.id _) (e x) (e y) = e (fAnd x y))
    (hOr : ∀ x y, semOr (LHom.id _) (e x) (e y) = e (fOr x y))
    (hNeg : ∀ x, semNeg (LHom.id _) (e x) = e x.neg)
    (hdes : ∀ x, e x ∈ M.designated ↔ des x = true)
    (p q : classicalPropLang.Term (Fin 2))
    (hm : ∀ a b : ThreeVal,
      des (evalClass fAnd fOr p a b) = true → des (evalClass fAnd fOr q a b) = true)
    {x y : B} (hp : p.realize ![x, y] ∈ P) : q.realize ![x, y] ∈ P := by
  refine filter_entails₁ hP p q (fun a b ha ↦ ?_) hp
  obtain ⟨a', rfl⟩ := e.surjective a; obtain ⟨b', rfl⟩ := e.surjective b
  rw [realize_evalClass e hAnd hOr hNeg, hdes] at ha ⊢; exact hm a' b' ha

/-- Two-premise deductive-filter inference verified by finite `ThreeVal` evaluation. -/
theorem filter_eval₂ {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    {Var : Type uV} [Infinite Var] {B : Type} [classicalPropLang.Structure B] {P : Set B}
    (hP : (M.logic Var).IsLogicFilter P) (e : ThreeVal ≃ M)
    {fAnd fOr : ThreeVal → ThreeVal → ThreeVal} {des : ThreeVal → Bool}
    (hAnd : ∀ x y, semAnd (LHom.id _) (e x) (e y) = e (fAnd x y))
    (hOr : ∀ x y, semOr (LHom.id _) (e x) (e y) = e (fOr x y))
    (hNeg : ∀ x, semNeg (LHom.id _) (e x) = e x.neg)
    (hdes : ∀ x, e x ∈ M.designated ↔ des x = true)
    (p₁ p₂ q : classicalPropLang.Term (Fin 2))
    (hm : ∀ a b : ThreeVal, des (evalClass fAnd fOr p₁ a b) = true →
      des (evalClass fAnd fOr p₂ a b) = true → des (evalClass fAnd fOr q a b) = true)
    {x y : B} (hp₁ : p₁.realize ![x, y] ∈ P) (hp₂ : p₂.realize ![x, y] ∈ P) :
    q.realize ![x, y] ∈ P := by
  refine filter_entails₂ hP p₁ p₂ q (fun a b h₁ h₂ ↦ ?_) hp₁ hp₂
  obtain ⟨a', rfl⟩ := e.surjective a; obtain ⟨b', rfl⟩ := e.surjective b
  rw [realize_evalClass e hAnd hOr hNeg, hdes] at h₁ h₂ ⊢; exact hm a' b' h₁ h₂

/-- Three-premise deductive-filter inference verified by finite `ThreeVal` evaluation. -/
theorem filter_eval₃ {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    {Var : Type uV} [Infinite Var] {B : Type} [classicalPropLang.Structure B] {P : Set B}
    (hP : (M.logic Var).IsLogicFilter P) (e : ThreeVal ≃ M)
    {fAnd fOr : ThreeVal → ThreeVal → ThreeVal} {des : ThreeVal → Bool}
    (hAnd : ∀ x y, semAnd (LHom.id _) (e x) (e y) = e (fAnd x y))
    (hOr : ∀ x y, semOr (LHom.id _) (e x) (e y) = e (fOr x y))
    (hNeg : ∀ x, semNeg (LHom.id _) (e x) = e x.neg)
    (hdes : ∀ x, e x ∈ M.designated ↔ des x = true)
    (p₁ p₂ p₃ q : classicalPropLang.Term (Fin 2))
    (hm : ∀ a b : ThreeVal, des (evalClass fAnd fOr p₁ a b) = true →
      des (evalClass fAnd fOr p₂ a b) = true → des (evalClass fAnd fOr p₃ a b) = true →
      des (evalClass fAnd fOr q a b) = true)
    {x y : B} (hp₁ : p₁.realize ![x, y] ∈ P) (hp₂ : p₂.realize ![x, y] ∈ P)
    (hp₃ : p₃.realize ![x, y] ∈ P) : q.realize ![x, y] ∈ P := by
  refine filter_entails_fin hP ![p₁, p₂, p₃] q (fun w hw ↦ ?_) ![x, y]
    (Fin.cases hp₁ (Fin.cases hp₂ (fun k ↦ by rw [Fin.eq_zero k]; exact hp₃)))
  obtain ⟨a', ha'⟩ := e.surjective (w 0); obtain ⟨b', hb'⟩ := e.surjective (w 1)
  have hw_eq : w = ![e a', e b'] := by rw [← fin2_eq w, ha', hb']
  have h₁ := hw 0; have h₂ := hw 1; have h₃ := hw 2
  rw [hw_eq, realize_evalClass e hAnd hOr hNeg, hdes] at h₁ h₂ h₃ ⊢; exact hm a' b' h₁ h₂ h₃

/-- Two-variable algebraic-class equation transfer verified by finite `ThreeVal` evaluation. -/
theorem algClass_eq_eval {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    {Var : Type uV} [Infinite Var] {B : Bundled.{0} classicalPropLang.Structure}
    (hB : B ∈ (M.logic Var).algClass.{0, 0, uV, 0}) (e : ThreeVal ≃ M)
    {fAnd fOr : ThreeVal → ThreeVal → ThreeVal}
    (hAnd : ∀ x y, semAnd (LHom.id _) (e x) (e y) = e (fAnd x y))
    (hOr : ∀ x y, semOr (LHom.id _) (e x) (e y) = e (fOr x y))
    (hNeg : ∀ x, semNeg (LHom.id _) (e x) = e x.neg)
    (t₁ t₂ : classicalPropLang.Term (Fin 2))
    (ht : ∀ a b : ThreeVal, evalClass fAnd fOr t₁ a b = evalClass fAnd fOr t₂ a b)
    (x y : B) : t₁.realize ![x, y] = t₂.realize ![x, y] := by
  refine eq_of_mem_algClass hB t₁ t₂ (fun w ↦ ?_) ![x, y]
  obtain ⟨a, ha⟩ := e.surjective (w 0); obtain ⟨b, hb⟩ := e.surjective (w 1)
  have hw : w = ![e a, e b] := by rw [← fin2_eq w, ha, hb]
  rw [hw, realize_evalClass e hAnd hOr hNeg, realize_evalClass e hAnd hOr hNeg, ht a b]

/-- Pointwise criterion for singleton algebraizability of `M.logic Var` via `(τ, ρ)`. -/
theorem isAlgebraizableWith_singleton_of_pointwise {L : Language.{0, 0}}
    (M : L.LogicalMatrix.{0, 0, 0}) (Var : Type uV)
    (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (ρ : Set (L.Term (Fin 2)))
    (hτ : ∀ x : M, x ∈ M.designated ↔ ∀ p ∈ τ, p.1.realize ![x] = p.2.realize ![x])
    (hρ : ∀ x y : M, x = y ↔ ∀ α ∈ ρ, α.realize ![x, y] ∈ M.designated) :
    (M.logic Var).IsAlgebraizableWith {Bundled.of (c := L.Structure) M} τ ρ := by
  let A_M : Bundled.{0} L.Structure := Bundled.of (c := L.Structure) M
  refine ⟨fun Γ φ ↦ ?_, fun φ ψ ↦ ?_⟩
  · rw [LogicalMatrix.logic_entails, LogicalMatrix.entails_iff, equationalEntailsSet_iff]
    refine ⟨fun h e he A hA v hv ↦ ?_, fun h v hv ↦ (hτ _).mpr fun p hp ↦ ?_⟩
    · rcases Set.mem_singleton_iff.mp hA with rfl
      refine (forall_realize_tauSubst_iff τ φ v).mpr ((hτ _).mp (h v fun γ hγ ↦ ?_)) e he
      exact (hτ _).mpr ((forall_realize_tauSubstSet_iff τ Γ v).mp hv γ hγ)
    · simpa using h (substSingle p.1 φ, substSingle p.2 φ) ⟨p, hp, rfl⟩ A_M
        (Set.mem_singleton A_M) v ((forall_realize_tauSubstSet_iff τ Γ v).mpr fun γ hγ ↦
          (hτ _).mp (hv γ hγ))
  · have hiff : ∀ v : Var → M,
        (∀ e ∈ tauSubstSet τ (rhoSubst ρ (φ, ψ)), e.1.realize v = e.2.realize v) ↔
          φ.realize v = ψ.realize v := fun v ↦ by
      rw [forall_realize_tauSubstSet_iff]; simp_rw [← hτ]
      rw [forall_realize_mem_rhoSubst_iff, ← hρ]
    refine ⟨fun e he A hA v hv ↦ ?_, ?_⟩
    · rcases Set.mem_singleton_iff.mp hA with rfl
      exact (hiff v).mpr (hv (φ, ψ) (Set.mem_singleton _)) e he
    · rw [equationalEntailsSet_singleton, equationalEntails_iff]
      intro A hA v hv; rcases Set.mem_singleton_iff.mp hA with rfl; exact (hiff v).mp hv

/-! ### 2. Maximal-Filter Separation Criteria for Assumption 1 -/

/-- Assumption 1 holds when every `B ∈ (M.logic Var).algClass` separates each maximal
`v₀`-omitting deductive filter `P` from `v₀` by a homomorphism `B →[L] M`. -/
theorem hasQuasivarietyAlg_of_maximal_filter_sep {L : Language.{0, 0}} [L.IsAlgebraic]
    (M : L.LogicalMatrix.{0, 0, 0}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) (Var : Type uV)
    (hsep : ∀ (B : Bundled.{0} L.Structure), B ∈ (M.logic Var).algClass.{0, 0, uV, 0} →
      ∀ (v₀ : B) (P : Set B),
        Maximal (fun G : Set B ↦ (M.logic Var).IsLogicFilter G ∧ v₀ ∉ G) P →
        ∃ h : B →[L] M, (∀ z ∈ P, h z ∈ M.designated) ∧ h v₀ ∉ M.designated) :
    HasQuasivarietyAlg M (M.logic Var) := by
  have : Finite M := hM.finite
  rw [hasQuasivarietyAlg_iff_algClass_subset_classISP M g hM Var]
  intro B hB; rw [mem_classISP_singleton_iff_forall_ne_exists_hom]; intro a b hab
  have hnot_bot : ¬ (⨅ (G : Set B) (_ : (M.logic Var).IsLogicFilter G),
      leibnizCong L B G) a b := by
    rw [VarSententialLogic.mem_algClass_iff_iInf_leibnizCong_eq_bot.mp hB, Congruence.bot_rel]
    exact hab
  simp only [Congruence.iInf_rel, not_forall] at hnot_bot
  rcases hnot_bot with ⟨G₀, hG₀, hnot_leib⟩; rw [leibnizCong_rel] at hnot_leib
  push Not at hnot_leib; rcases hnot_leib with ⟨n, t, p, hdiff⟩
  rcases (hdiff.elim (fun ⟨ha, hb⟩ ↦ ⟨_, _, Or.inl ⟨rfl, rfl⟩, ha, hb⟩)
      fun ⟨ha, hb⟩ ↦ ⟨_, _, Or.inr ⟨rfl, rfl⟩, hb, ha⟩ :
      ∃ u v : B, (u = t.realize (Fin.cons a p) ∧ v = t.realize (Fin.cons b p) ∨
        u = t.realize (Fin.cons b p) ∧ v = t.realize (Fin.cons a p)) ∧ u ∈ G₀ ∧ v ∉ G₀) with
    ⟨u₀, v₀, huv_cases, hu₀, hv₀⟩
  let S : Set (Set B) := {G : Set B | (M.logic Var).IsLogicFilter G ∧ v₀ ∉ G}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub :=
    fun c hcS hc_chain hc_ne ↦ ⟨⋃₀ c, ⟨VarSententialLogic.isLogicFilter_sUnion_of_directedOn
      (M.isFinitary_logic Var) hc_ne hc_chain.directedOn fun s hs ↦ (hcS hs).1,
      fun ⟨s, hs, hvs⟩ ↦ (hcS hs).2 hvs⟩, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
  obtain ⟨P, hG₀P, hPmax⟩ := zorn_subset_nonempty S hchain G₀ ⟨hG₀, hv₀⟩
  obtain ⟨h, hhP, hhv₀⟩ := hsep B hB v₀ P hPmax
  refine ⟨h, fun hab_h ↦ hhv₀ ?_⟩
  have hu₀_des : h u₀ ∈ M.designated := hhP u₀ (hG₀P hu₀)
  have hcons : h (t.realize (Fin.cons a p)) = h (t.realize (Fin.cons b p)) := by
    rw [← HomClass.realize_term h, ← HomClass.realize_term h]
    congr 1; funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; simp [hab_h]
  rcases huv_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rwa [← hcons]
  · rwa [hcons]

/-- Term realization depends only on valuation values at variables in `t.varFinset`. -/
theorem term_realize_congr {L : Language.{u, v}} {α : Type*} [DecidableEq α]
    {B : Type*} [L.Structure B] {t : L.Term α} {v₁ v₂ : α → B}
    (h : ∀ x ∈ t.varFinset, v₁ x = v₂ x) : t.realize v₁ = t.realize v₂ := by
  induction t with
  | var x => exact h x (Finset.mem_singleton_self x)
  | func f ts ih =>
    simp only [Term.realize_func]; congr 1; funext i
    exact ih i fun x hx ↦ h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)

/-- Double negation transfers from `M` to every algebra `B ∈ (M.logic Var).algClass`. -/
theorem semNeg_semNeg_of_algClass {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    (hM : IsSubclassicalMatrix (LHom.id _) M) {Var : Type uV} [Infinite Var]
    {B : Bundled.{0} classicalPropLang.Structure}
    (hB : B ∈ (M.logic Var).algClass.{0, 0, uV, 0}) (x : B) :
    semNeg (LHom.id _) (semNeg (LHom.id _) x) = x := by
  simpa only [realize_classicalNeg, Term.realize_var, Matrix.cons_val_zero] using
    eq_of_mem_algClass hB (classicalNeg (classicalNeg (Term.var 0))) (Term.var 0)
      (fun w ↦ by simpa only [realize_classicalNeg, Term.realize_var] using
        hM.semNeg_semNeg (w 0)) ![x]

/-- A proper deductive filter `P` (missing `v₀`) cannot contain both `z` and `¬z` under EFQ. -/
theorem filter_not_both_neg {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    {Var : Type uV} [Infinite Var] {B : Type} [classicalPropLang.Structure B] {v₀ : B}
    {P : Set B} (hP : (M.logic Var).IsLogicFilter P) (hv₀ : v₀ ∉ P)
    (hefq : ∀ a : M, ¬ (a ∈ M.designated ∧ semNeg (LHom.id _) a ∈ M.designated))
    (z : B) : ¬ (z ∈ P ∧ semNeg (LHom.id _) z ∈ P) := fun ⟨hz, hnz⟩ ↦ hv₀ <|
  filter_entails₂ hP (Term.var 0) (classicalNeg (Term.var 0)) (Term.var 1)
    (fun a _ h1 h2 ↦ False.elim (hefq a ⟨by simpa using h1,
      by simpa only [realize_classicalNeg, Term.realize_var, Matrix.cons_val_zero] using h2⟩))
    (by simpa using hz)
    (by simpa only [realize_classicalNeg, Term.realize_var, Matrix.cons_val_zero] using hnz)

/-- Constructs `B →[classicalPropLang] M` from negation and disjunction preservation via De Morgan
conjunction definability on `B ∈ (M.logic Var).algClass`. -/
def mkClassicalHom {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    {Var : Type uV} [Infinite Var] {B : Bundled.{0} classicalPropLang.Structure}
    (hB : B ∈ (M.logic Var).algClass.{0, 0, uV, 0})
    (hdm : ∀ a b : M, semNeg (LHom.id _) (semOr (LHom.id _) (semNeg (LHom.id _) a)
      (semNeg (LHom.id _) b)) = semAnd (LHom.id _) a b)
    (f : B → M) (hneg : ∀ x : B, f (semNeg (LHom.id _) x) = semNeg (LHom.id _) (f x))
    (hor : ∀ x y : B, f (semOr (LHom.id _) x y) = semOr (LHom.id _) (f x) (f y)) :
    B →[classicalPropLang] M where
  toFun := f
  map_fun' {n} sym xs := by
    cases sym with
    | andSym =>
      have hB_dm : ∀ x y : B, semAnd (LHom.id _) x y = semNeg (LHom.id _)
          (semOr (LHom.id _) (semNeg (LHom.id _) x) (semNeg (LHom.id _) y)) := fun x y ↦ by
        simpa only [realize_classicalAnd, realize_classicalOr, realize_classicalNeg,
          Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] using (eq_of_mem_algClass
          hB (classicalNeg (classicalOr (classicalNeg (Term.var 0)) (classicalNeg (Term.var 1))))
          (classicalAnd (Term.var 0) (Term.var 1)) (fun w ↦ by
            simpa only [realize_classicalAnd, realize_classicalOr, realize_classicalNeg,
              Term.realize_var] using hdm (w 0) (w 1)) ![x, y]).symm
      rw [← fin2_eq xs, ← fin2_eq (f ∘ ![xs 0, xs 1])]
      change f (semAnd (LHom.id _) (xs 0) (xs 1)) = semAnd (LHom.id _) (f (xs 0)) (f (xs 1))
      rw [hB_dm, hneg, hor, hneg, hneg, hdm]
    | orSym => rw [← fin2_eq xs, ← fin2_eq (f ∘ ![xs 0, xs 1])]; exact hor (xs 0) (xs 1)
    | negSym => rw [← fin1_eq xs, ← fin1_eq (f ∘ ![xs 0])]; exact hneg (xs 0)
  map_rel' r _ := Empty.elim r

/-- Pointwise evaluation of `mkClassicalHom`. -/
@[simp] theorem mkClassicalHom_apply {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    {Var : Type uV} [Infinite Var] {B : Bundled.{0} classicalPropLang.Structure}
    (hB : B ∈ (M.logic Var).algClass.{0, 0, uV, 0}) (hdm : ∀ a b : M, semNeg (LHom.id _)
      (semOr (LHom.id _) (semNeg (LHom.id _) a) (semNeg (LHom.id _) b)) = semAnd (LHom.id _) a b)
    (f : B → M) (hneg : ∀ x : B, f (semNeg (LHom.id _) x) = semNeg (LHom.id _) (f x))
    (hor : ∀ x y : B, f (semOr (LHom.id _) x y) = semOr (LHom.id _) (f x) (f y)) (x : B) :
    mkClassicalHom hB hdm f hneg hor x = f x := by
  dsimp only [mkClassicalHom]; rfl

/-- Any maximal `v₀`-omitting deductive filter `P` is disjunction-prime when `semOr` satisfies
introduction, disjunction property, idempotence, and commutativity in `M`. -/
theorem hor_iff_of_or_prime {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    (hM : IsSubclassicalMatrix (LHom.id _) M) {Var : Type uV} [Infinite Var]
    (hor_left : ∀ a b : M, a ∈ M.designated → semOr (LHom.id _) a b ∈ M.designated)
    (hor_mem : ∀ a b : M,
      semOr (LHom.id _) a b ∈ M.designated → a ∈ M.designated ∨ b ∈ M.designated)
    (hor_idem : ∀ a : M, semOr (LHom.id _) a a = a)
    (hor_comm : ∀ a b : M, semOr (LHom.id _) a b = semOr (LHom.id _) b a)
    {B : Bundled.{0} classicalPropLang.Structure}
    (hB : B ∈ (M.logic Var).algClass.{0, 0, uV, 0}) {v₀ : B} {P : Set B}
    (hPmax : Maximal (fun G : Set B ↦ (M.logic Var).IsLogicFilter G ∧ v₀ ∉ G) P)
    (x y : B) : semOr (LHom.id _) x y ∈ P ↔ x ∈ P ∨ y ∈ P := by
  classical
  have : Finite M := hM.finite; have hP := hPmax.1.1
  have hB_comm : ∀ c d : B, semOr (LHom.id _) c d = semOr (LHom.id _) d c := fun c d ↦ by
    simpa only [realize_classicalOr, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using eq_of_mem_algClass hB
      (classicalOr (Term.var 0) (Term.var 1)) (classicalOr (Term.var 1) (Term.var 0))
      (fun w ↦ by simpa only [realize_classicalOr, Term.realize_var] using hor_comm (w 0) (w 1))
      ![c, d]
  have hor_right : ∀ a b : M, b ∈ M.designated → semOr (LHom.id _) a b ∈ M.designated :=
    fun a b hb ↦ hor_comm b a ▸ hor_left b a hb
  have h_in_right : ∀ c p : B, p ∈ P → semOr (LHom.id _) c p ∈ P := fun c p hp ↦ by
    simpa only [realize_classicalOr, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using filter_entails₁ hP (Term.var 1)
      (classicalOr (Term.var 0) (Term.var 1)) (fun a b hb ↦ by
        simpa only [realize_classicalOr, Term.realize_var, Matrix.cons_val_zero,
          Matrix.cons_val_one] using hor_right a b (by simpa using hb)) (by simpa using hp)
  refine ⟨fun hab ↦ ?_, fun h ↦ h.elim (fun hx ↦ hB_comm y x ▸ h_in_right y x hx)
    (h_in_right x y)⟩
  have h_left_filt : ∀ c : B, (M.logic Var).IsLogicFilter {d : B | semOr (LHom.id _) c d ∈ P} :=
    fun c Γ φ hΓφ v hv ↦ by
      obtain ⟨Δ, hΔΓ, hΔφ⟩ := M.isFinitary_logic Var hΓφ
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (Δ.biUnion Term.varFinset ∪ φ.varFinset)
      have hzΔ : ∀ δ ∈ Δ, z ∉ δ.varFinset := fun δ hδ hm ↦
        hz (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨δ, hδ, hm⟩))
      let v' : Var → B := fun u ↦ if u = z then c else v u
      have hv_congr : ∀ t : classicalPropLang.Term Var, z ∉ t.varFinset →
          t.realize v' = t.realize v := fun t ht ↦ term_realize_congr fun u hu ↦ by
        dsimp only [v']; exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hu) ht
      have hent : (M.logic Var).Entails ((fun δ ↦ classicalOr (Term.var z) δ) '' ↑Δ)
          (classicalOr (Term.var z) φ) := by
        rw [LogicalMatrix.logic_entails, LogicalMatrix.entails_iff]
        intro w hw; simp only [realize_classicalOr, Term.realize_var]
        by_cases hwz : w z ∈ M.designated
        · exact hor_left (w z) (φ.realize w) hwz
        · refine hor_right (w z) (φ.realize w) (hΔφ w fun δ hδ ↦ ?_)
          have hmem := hw (classicalOr (Term.var z) δ) (Set.mem_image_of_mem _ hδ)
          simp only [realize_classicalOr, Term.realize_var] at hmem
          exact (hor_mem _ _ hmem).resolve_left hwz
      have hres := VarSententialLogic.isLogicFilter_iff.mp hP hent v' (by
        rintro _ ⟨δ, hδ, rfl⟩
        simp only [realize_classicalOr, Term.realize_var, v', ↓reduceIte, hv_congr δ (hzΔ δ hδ)]
        exact hv δ (hΔΓ hδ))
      simp only [realize_classicalOr, Term.realize_var, v', ↓reduceIte,
        hv_congr φ (fun hm ↦ hz (Finset.mem_union_right _ hm))] at hres
      exact hres
  by_contra hnot; push Not at hnot
  have hv₀_right : semOr (LHom.id _) y v₀ ∈ P := by_contra fun hv₀r ↦
    hnot.1 (hPmax.2 ⟨h_left_filt y, hv₀r⟩ (fun p hp ↦ h_in_right y p hp)
      (Set.mem_ofPred.mpr (by rw [hB_comm]; exact hab)))
  have hv₀_left : semOr (LHom.id _) v₀ v₀ ∈ P := by_contra fun hv₀l ↦
    hnot.2 (hPmax.2 ⟨h_left_filt v₀, hv₀l⟩ (fun p hp ↦ h_in_right v₀ p hp)
      (Set.mem_ofPred.mpr (by rw [hB_comm]; exact hv₀_right)))
  have hidem : semOr (LHom.id _) v₀ v₀ = v₀ := by
    simpa only [realize_classicalOr, Term.realize_var, Matrix.cons_val_zero] using
      eq_of_mem_algClass hB (classicalOr (Term.var 0) (Term.var 0)) (Term.var 0) (fun w ↦ by
        simpa only [realize_classicalOr, Term.realize_var] using hor_idem (w 0)) ![v₀]
  exact hPmax.1.2 (hidem ▸ hv₀_left)

/-! ### 3. Strict-Designate and Paraconsistent Separation Maps -/

/-- Maps filter indicators `(z ∈ P, ¬z ∈ P)` to `ThreeVal` for strict-designate matrices. -/
@[expose] def strictVal (p np : Bool) : ThreeVal :=
  if p then .one else if np then .zero else .half

/-- Maps filter indicators `(z ∈ P, ¬z ∈ P)` to `ThreeVal` for paraconsistent matrices. -/
@[expose] def paraVal (p np : Bool) : ThreeVal :=
  if p then (if np then .half else .one) else .zero

/-- Separation map from `B` into a strict-designate matrix `M` along a consistent filter `P`. -/
noncomputable def strictSepFun {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    (hM : IsSubclassicalMatrix (LHom.id _) M) {B : Type} [classicalPropLang.Structure B]
    (P : Set B) (z : B) : M :=
  @ite M (z ∈ P) (Classical.propDecidable _) (oneVal M (LHom.id _) hM)
    (@ite M (semNeg (LHom.id _) z ∈ P) (Classical.propDecidable _)
      (zeroVal M (LHom.id _) hM) (halfVal M (LHom.id _) hM))

/-- `strictSepFun` commutes with `semNeg` under double negation and filter consistency. -/
theorem strictSepFun_neg {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    (hM : IsSubclassicalMatrix (LHom.id _) M) {B : Type} [classicalPropLang.Structure B]
    (P : Set B) (hdneg : ∀ x : B, semNeg (LHom.id _) (semNeg (LHom.id _) x) = x)
    (hnot_both : ∀ x : B, ¬ (x ∈ P ∧ semNeg (LHom.id _) x ∈ P)) (x : B) :
    strictSepFun hM P (semNeg (LHom.id _) x) = semNeg (LHom.id _) (strictSepFun hM P x) := by
  dsimp only [strictSepFun]
  by_cases hx : x ∈ P <;> by_cases hnx : semNeg (LHom.id _) x ∈ P
  · exact False.elim (hnot_both x ⟨hx, hnx⟩)
  · simp [hx, hnx, hdneg x]
  · simp [hx, hnx]
  · simp [hx, hnx, hdneg x]

private lemma sep_or_via_val {M : classicalPropLang.LogicalMatrix.{0, 0, 0}} (e : ThreeVal ≃ M)
    {fOr : ThreeVal → ThreeVal → ThreeVal}
    (hor : ∀ a b : ThreeVal, semOr (LHom.id _) (e a) (e b) = e (fOr a b))
    {B : Type} [classicalPropLang.Structure B] {P : Set B}
    (sep : B → M) (val : Bool → Bool → ThreeVal)
    (hsep : ∀ z : B, ∀ pz npz : Bool, (pz = true ↔ z ∈ P) →
      (npz = true ↔ semNeg (LHom.id _) z ∈ P) → sep z = e (val pz npz))
    (hor_iff : ∀ x y : B, semOr (LHom.id _) x y ∈ P ↔ x ∈ P ∨ y ∈ P)
    (hnor : Bool → Bool → Bool → Bool → Bool)
    (hhnor : ∀ x y : B, ∀ px pnx py pny : Bool,
      (px = true ↔ x ∈ P) → (pnx = true ↔ semNeg (LHom.id _) x ∈ P) →
      (py = true ↔ y ∈ P) → (pny = true ↔ semNeg (LHom.id _) y ∈ P) →
      (semNeg (LHom.id _) (semOr (LHom.id _) x y) ∈ P ↔ hnor px pnx py pny = true)) (x y : B)
    (htab : ∀ px pnx py pny : Bool, (px = true ↔ x ∈ P) →
      (pnx = true ↔ semNeg (LHom.id _) x ∈ P) → (py = true ↔ y ∈ P) →
      (pny = true ↔ semNeg (LHom.id _) y ∈ P) →
      val (px || py) (hnor px pnx py pny) = fOr (val px pnx) (val py pny)) :
    sep (semOr (LHom.id _) x y) = semOr (LHom.id _) (sep x) (sep y) := by
  classical
  let px := decide (x ∈ P); let pnx := decide (semNeg (LHom.id _) x ∈ P)
  let py := decide (y ∈ P); let pny := decide (semNeg (LHom.id _) y ∈ P)
  have hor_b : (px || py) = true ↔ semOr (LHom.id _) x y ∈ P := by
    simp only [px, py, Bool.or_eq_true, decide_eq_true_iff, hor_iff]
  rw [hsep x px pnx decide_eq_true_iff decide_eq_true_iff,
    hsep y py pny decide_eq_true_iff decide_eq_true_iff,
    hsep (semOr (LHom.id _) x y) (px || py) (hnor px pnx py pny) hor_b
      (hhnor x y px pnx py pny decide_eq_true_iff decide_eq_true_iff
        decide_eq_true_iff decide_eq_true_iff).symm, hor]
  exact congrArg e (htab px pnx py pny decide_eq_true_iff decide_eq_true_iff
    decide_eq_true_iff decide_eq_true_iff)

/-- `strictSepFun` preserves `semOr` when disjunction is prime on `P` and `hnor` matches `fOr` on
`strictVal`. -/
theorem strictSepFun_or {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    (hM : IsSubclassicalMatrix (LHom.id _) M) (e : ThreeVal ≃ M)
    {fOr : ThreeVal → ThreeVal → ThreeVal} (h0 : zeroVal M (LHom.id _) hM = e .zero)
    (hh : halfVal M (LHom.id _) hM = e .half) (h1 : oneVal M (LHom.id _) hM = e .one)
    (hor : ∀ a b : ThreeVal, semOr (LHom.id _) (e a) (e b) = e (fOr a b))
    {B : Type} [classicalPropLang.Structure B] {P : Set B}
    (hor_iff : ∀ x y : B, semOr (LHom.id _) x y ∈ P ↔ x ∈ P ∨ y ∈ P)
    (hnot_both : ∀ x : B, ¬ (x ∈ P ∧ semNeg (LHom.id _) x ∈ P))
    (hnor : Bool → Bool → Bool → Bool → Bool)
    (hhnor : ∀ x y : B, ∀ px pnx py pny : Bool,
      (px = true ↔ x ∈ P) → (pnx = true ↔ semNeg (LHom.id _) x ∈ P) →
      (py = true ↔ y ∈ P) → (pny = true ↔ semNeg (LHom.id _) y ∈ P) →
      (semNeg (LHom.id _) (semOr (LHom.id _) x y) ∈ P ↔ hnor px pnx py pny = true))
    (htab : ∀ px pnx py pny : Bool, !(px && pnx) = true → !(py && pny) = true →
      strictVal (px || py) (hnor px pnx py pny) = fOr (strictVal px pnx) (strictVal py pny))
    (x y : B) :
    strictSepFun hM P (semOr (LHom.id _) x y) =
      semOr (LHom.id _) (strictSepFun hM P x) (strictSepFun hM P y) := by
  refine sep_or_via_val e hor (strictSepFun hM P) strictVal (fun z pz npz hp hnp ↦ by
    by_cases h₁ : z ∈ P
    · simp [strictSepFun, strictVal, h₁, hp.mpr h₁, h1]
    · by_cases h₂ : semNeg (LHom.id _) z ∈ P
      · simp [strictSepFun, strictVal, h₁, h₂, Bool.eq_false_iff.mpr (mt hp.mp h₁), hnp.mpr h₂,
          h0]
      · simp [strictSepFun, strictVal, h₁, h₂, Bool.eq_false_iff.mpr (mt hp.mp h₁),
          Bool.eq_false_iff.mpr (mt hnp.mp h₂), hh])
    hor_iff hnor hhnor x y fun px pnx py pny hpx hpnx hpy hpny ↦ htab px pnx py pny
      (match px, pnx with
       | false, _ => rfl | true, false => rfl
       | true, true => absurd ⟨hpx.mp rfl, hpnx.mp rfl⟩ (hnot_both x))
      (match py, pny with
       | false, _ => rfl | true, false => rfl
       | true, true => absurd ⟨hpy.mp rfl, hpny.mp rfl⟩ (hnot_both y))

private lemma hdm_of_check {M : classicalPropLang.LogicalMatrix.{0, 0, 0}} (e : ThreeVal ≃ M)
    {fAnd fOr : ThreeVal → ThreeVal → ThreeVal}
    (hAnd : ∀ x y, semAnd (LHom.id _) (e x) (e y) = e (fAnd x y))
    (hOr : ∀ x y, semOr (LHom.id _) (e x) (e y) = e (fOr x y))
    (hNeg : ∀ x, semNeg (LHom.id _) (e x) = e x.neg)
    (hdm : ∀ a b : ThreeVal, fOr a.neg b.neg = (fAnd a b).neg) (a b : M) :
    semNeg (LHom.id _) (semOr (LHom.id _) (semNeg (LHom.id _) a) (semNeg (LHom.id _) b)) =
      semAnd (LHom.id _) a b := by
  obtain ⟨x, rfl⟩ := e.surjective a; obtain ⟨y, rfl⟩ := e.surjective b
  rw [hNeg, hNeg, hOr, hNeg, hAnd, hdm, ThreeVal.neg_neg]

private lemma hor_iff_of_check {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    (hM : IsSubclassicalMatrix (LHom.id _) M) (e : ThreeVal ≃ M)
    {fOr : ThreeVal → ThreeVal → ThreeVal} {des : ThreeVal → Bool}
    (hOr : ∀ x y, semOr (LHom.id _) (e x) (e y) = e (fOr x y))
    (hdes : ∀ x, e x ∈ M.designated ↔ des x = true) (Var : Type uV) [Infinite Var]
    (h_left : ∀ a b : ThreeVal, des a = true → des (fOr a b) = true)
    (h_mem : ∀ a b : ThreeVal, des (fOr a b) = true → des a = true ∨ des b = true)
    (h_idem : ∀ a : ThreeVal, fOr a a = a) (h_comm : ∀ a b : ThreeVal, fOr a b = fOr b a)
    {B : Bundled.{0} classicalPropLang.Structure}
    (hB : B ∈ (M.logic Var).algClass.{0, 0, uV, 0}) {v₀ : B} {P : Set B}
    (hPmax : Maximal (fun G : Set B ↦ (M.logic Var).IsLogicFilter G ∧ v₀ ∉ G) P) :
    ∀ x y : B, semOr (LHom.id _) x y ∈ P ↔ x ∈ P ∨ y ∈ P := by
  have he₂ : ∀ (Q : M → M → Prop),
      (∀ x y : ThreeVal, Q (e x) (e y)) → ∀ a b : M, Q a b := fun Q hQ a b ↦ by
    obtain ⟨x, rfl⟩ := e.surjective a; obtain ⟨y, rfl⟩ := e.surjective b; exact hQ x y
  exact hor_iff_of_or_prime hM
    (he₂ _ fun a b ha ↦ by rw [hOr, hdes]; rw [hdes] at ha; exact h_left a b ha)
    (he₂ _ fun a b hab ↦ by rw [hOr, hdes] at hab; simp only [hdes]; exact h_mem a b hab)
    (fun a ↦ by obtain ⟨x, rfl⟩ := e.surjective a; rw [hOr, h_idem])
    (he₂ _ fun a b ↦ by rw [hOr, hOr, h_comm]) hB hPmax

/-- Strict-designate maximal-filter separation criterion for Assumption 1 over infinite `Var`. -/
theorem hasQuasivarietyAlg_strict_sep
    (M : classicalPropLang.LogicalMatrix.{0, 0, 0}) (hM : IsSubclassicalMatrix (LHom.id _) M)
    (e : ThreeVal ≃ M) {fAnd fOr : ThreeVal → ThreeVal → ThreeVal} {des : ThreeVal → Bool}
    (hAnd : ∀ x y, semAnd (LHom.id _) (e x) (e y) = e (fAnd x y))
    (hOr : ∀ x y, semOr (LHom.id _) (e x) (e y) = e (fOr x y))
    (hNeg : ∀ x, semNeg (LHom.id _) (e x) = e x.neg)
    (hdes : ∀ x, e x ∈ M.designated ↔ des x = true)
    (Var : Type uV) [Infinite Var]
    (hcheck : (des .half = false) ∧
      (∀ a b : ThreeVal, fOr a.neg b.neg = (fAnd a b).neg) ∧
      (∀ a : ThreeVal, !(des a && des a.neg) = true) ∧
      (∀ a b : ThreeVal, des a = true → des (fOr a b) = true) ∧
      (∀ a b : ThreeVal, des (fOr a b) = true → des a = true ∨ des b = true) ∧
      (∀ a : ThreeVal, fOr a a = a) ∧ (∀ a b : ThreeVal, fOr a b = fOr b a))
    (hor_sep : ∀ (B : Bundled.{0} classicalPropLang.Structure),
      B ∈ (M.logic Var).algClass.{0, 0, uV, 0} → ∀ (v₀ : B) (P : Set B),
      Maximal (fun G : Set B ↦ (M.logic Var).IsLogicFilter G ∧ v₀ ∉ G) P →
      (∀ x y : B, semOr (LHom.id _) x y ∈ P ↔ x ∈ P ∨ y ∈ P) →
      (∀ x : B, ¬ (x ∈ P ∧ semNeg (LHom.id _) x ∈ P)) →
      ∀ x y : B, strictSepFun hM P (semOr (LHom.id _) x y) =
        semOr (LHom.id _) (strictSepFun hM P x) (strictSepFun hM P y)) :
    HasQuasivarietyAlg M (M.logic Var) := by
  have hhalf : halfVal M (LHom.id _) hM ∉ M.designated := by
    rw [(halfVal_eq hM (by rw [hNeg, ThreeVal.neg_half])).symm, hdes, hcheck.1]; decide
  have hnot_both_m : ∀ a : M, ¬ (a ∈ M.designated ∧ semNeg (LHom.id _) a ∈ M.designated) := by
    rintro a ⟨h1, h2⟩; obtain ⟨x, rfl⟩ := e.surjective a; rw [hdes] at h1; rw [hNeg, hdes] at h2
    have hc := hcheck.2.2.1 x; simp only [h1, h2, Bool.and_self] at hc
    exact absurd hc (by decide)
  refine hasQuasivarietyAlg_of_maximal_filter_sep M (LHom.id _) hM Var fun B hB v₀ P hPmax ↦ ?_
  have hor_iff := hor_iff_of_check hM e hOr hdes Var hcheck.2.2.2.1 hcheck.2.2.2.2.1
    hcheck.2.2.2.2.2.1 hcheck.2.2.2.2.2.2 hB hPmax
  have hdneg := semNeg_semNeg_of_algClass hM hB
  have hnot_both := filter_not_both_neg hPmax.1.1 hPmax.1.2 hnot_both_m
  refine ⟨mkClassicalHom hB (hdm_of_check e hAnd hOr hNeg hcheck.2.1) (strictSepFun hM P)
    (strictSepFun_neg hM P hdneg hnot_both) (hor_sep B hB v₀ P hPmax hor_iff hnot_both), ?_, ?_⟩
  · exact fun z hz ↦ by
      simpa only [mkClassicalHom_apply, strictSepFun, hz, ↓reduceIte] using
        oneVal_mem_designated M _ hM
  · by_cases hnv₀ : semNeg (LHom.id _) v₀ ∈ P <;>
      simp only [mkClassicalHom_apply, strictSepFun, hPmax.1.2, hnv₀, ↓reduceIte]
    exacts [zeroVal_notMem_designated M _ hM, hhalf]

/-- Separation map from `B` into a paraconsistent matrix `M` along an exhaustive filter `P`. -/
noncomputable def paraSepFun {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    (hM : IsSubclassicalMatrix (LHom.id _) M) {B : Type} [classicalPropLang.Structure B]
    (P : Set B) (z : B) : M :=
  @ite M (z ∈ P) (Classical.propDecidable _)
    (@ite M (semNeg (LHom.id _) z ∈ P) (Classical.propDecidable _)
      (halfVal M (LHom.id _) hM) (oneVal M (LHom.id _) hM))
    (zeroVal M (LHom.id _) hM)

/-- `paraSepFun` commutes with `semNeg` under double negation and filter exhaustiveness. -/
theorem paraSepFun_neg {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    (hM : IsSubclassicalMatrix (LHom.id _) M) {B : Type} [classicalPropLang.Structure B]
    (P : Set B) (hdneg : ∀ x : B, semNeg (LHom.id _) (semNeg (LHom.id _) x) = x)
    (hem : ∀ x : B, x ∈ P ∨ semNeg (LHom.id _) x ∈ P) (x : B) :
    paraSepFun hM P (semNeg (LHom.id _) x) = semNeg (LHom.id _) (paraSepFun hM P x) := by
  dsimp only [paraSepFun]
  by_cases h1 : x ∈ P <;> by_cases h2 : semNeg (LHom.id _) x ∈ P
  · simp [h1, h2, hdneg x]
  · simp [h1, h2]
  · simp [h1, h2, hdneg x]
  · exact False.elim ((hem x).elim h1 h2)

/-- `paraSepFun` preserves `semOr` when disjunction is prime on `P` and `hnor` matches `fOr` on
`paraVal`. -/
theorem paraSepFun_or {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    (hM : IsSubclassicalMatrix (LHom.id _) M) (e : ThreeVal ≃ M)
    {fOr : ThreeVal → ThreeVal → ThreeVal} (h0 : zeroVal M (LHom.id _) hM = e .zero)
    (hh : halfVal M (LHom.id _) hM = e .half) (h1 : oneVal M (LHom.id _) hM = e .one)
    (hor : ∀ a b : ThreeVal, semOr (LHom.id _) (e a) (e b) = e (fOr a b))
    {B : Type} [classicalPropLang.Structure B] {P : Set B}
    (hor_iff : ∀ x y : B, semOr (LHom.id _) x y ∈ P ↔ x ∈ P ∨ y ∈ P)
    (hem : ∀ x : B, x ∈ P ∨ semNeg (LHom.id _) x ∈ P)
    (hnor : Bool → Bool → Bool → Bool → Bool)
    (hhnor : ∀ x y : B, ∀ px pnx py pny : Bool,
      (px = true ↔ x ∈ P) → (pnx = true ↔ semNeg (LHom.id _) x ∈ P) →
      (py = true ↔ y ∈ P) → (pny = true ↔ semNeg (LHom.id _) y ∈ P) →
      (semNeg (LHom.id _) (semOr (LHom.id _) x y) ∈ P ↔ hnor px pnx py pny = true))
    (htab : ∀ px pnx py pny : Bool, (px || pnx) = true → (py || pny) = true →
      paraVal (px || py) (hnor px pnx py pny) = fOr (paraVal px pnx) (paraVal py pny))
    (x y : B) :
    paraSepFun hM P (semOr (LHom.id _) x y) =
      semOr (LHom.id _) (paraSepFun hM P x) (paraSepFun hM P y) := by
  refine sep_or_via_val e hor (paraSepFun hM P) paraVal (fun z pz npz hp hnp ↦ by
    by_cases h₁ : z ∈ P
    · by_cases h₂ : semNeg (LHom.id _) z ∈ P
      · simp [paraSepFun, paraVal, h₁, h₂, hp.mpr h₁, hnp.mpr h₂, hh]
      · simp [paraSepFun, paraVal, h₁, h₂, hp.mpr h₁, Bool.eq_false_iff.mpr (mt hnp.mp h₂), h1]
    · simp [paraSepFun, paraVal, h₁, Bool.eq_false_iff.mpr (mt hp.mp h₁), h0])
    hor_iff hnor hhnor x y fun px pnx py pny hpx hpnx hpy hpny ↦ htab px pnx py pny
      ((hem x).elim (fun hx ↦ by rw [hpx.mpr hx]; rfl)
        (fun hnx ↦ by rw [hpnx.mpr hnx, Bool.or_true]))
      ((hem y).elim (fun hy ↦ by rw [hpy.mpr hy]; rfl)
        (fun hny ↦ by rw [hpny.mpr hny, Bool.or_true]))

/-- Paraconsistent maximal-filter separation criterion for Assumption 1 over infinite `Var`. -/
theorem hasQuasivarietyAlg_para_sep
    (M : classicalPropLang.LogicalMatrix.{0, 0, 0}) (hM : IsSubclassicalMatrix (LHom.id _) M)
    (e : ThreeVal ≃ M) {fAnd fOr : ThreeVal → ThreeVal → ThreeVal} {des : ThreeVal → Bool}
    (hAnd : ∀ x y, semAnd (LHom.id _) (e x) (e y) = e (fAnd x y))
    (hOr : ∀ x y, semOr (LHom.id _) (e x) (e y) = e (fOr x y))
    (hNeg : ∀ x, semNeg (LHom.id _) (e x) = e x.neg)
    (hdes : ∀ x, e x ∈ M.designated ↔ des x = true)
    (Var : Type uV) [Infinite Var]
    (hcheck : (des .half = true) ∧
      (∀ a b : ThreeVal, fOr a.neg b.neg = (fAnd a b).neg) ∧
      (∀ a : ThreeVal, des (fOr a a.neg) = true) ∧
      (∀ a b : ThreeVal, des a = true → des (fOr a b) = true) ∧
      (∀ a b : ThreeVal, des (fOr a b) = true → des a = true ∨ des b = true) ∧
      (∀ a : ThreeVal, fOr a a = a) ∧ (∀ a b : ThreeVal, fOr a b = fOr b a))
    (hor_sep : ∀ (B : Bundled.{0} classicalPropLang.Structure),
      B ∈ (M.logic Var).algClass.{0, 0, uV, 0} → ∀ (v₀ : B) (P : Set B),
      Maximal (fun G : Set B ↦ (M.logic Var).IsLogicFilter G ∧ v₀ ∉ G) P →
      (∀ x y : B, semOr (LHom.id _) x y ∈ P ↔ x ∈ P ∨ y ∈ P) →
      (∀ x : B, x ∈ P ∨ semNeg (LHom.id _) x ∈ P) →
      ∀ x y : B, paraSepFun hM P (semOr (LHom.id _) x y) =
        semOr (LHom.id _) (paraSepFun hM P x) (paraSepFun hM P y)) :
    HasQuasivarietyAlg M (M.logic Var) := by
  have hhalf : halfVal M (LHom.id _) hM ∈ M.designated := by
    rw [(halfVal_eq hM (by rw [hNeg, ThreeVal.neg_half])).symm, hdes, hcheck.1]
  refine hasQuasivarietyAlg_of_maximal_filter_sep M (LHom.id _) hM Var fun B hB v₀ P hPmax ↦ ?_
  have hor_iff := hor_iff_of_check hM e hOr hdes Var hcheck.2.2.2.1 hcheck.2.2.2.2.1
    hcheck.2.2.2.2.2.1 hcheck.2.2.2.2.2.2 hB hPmax
  have hdneg := semNeg_semNeg_of_algClass hM hB
  have hem : ∀ x : B, x ∈ P ∨ semNeg (LHom.id _) x ∈ P := fun x ↦ (hor_iff x _).mp <| by
    simpa only [realize_classicalOr, realize_classicalNeg, Term.realize_var,
      Matrix.cons_val_zero] using filter_entails_fin hPmax.1.1 (n := 1) (k := 0) (fun i ↦ i.elim0)
      (classicalOr (Term.var 0) (classicalNeg (Term.var 0))) (fun w _ ↦ by
        obtain ⟨y, hy⟩ := e.surjective (w 0)
        simpa only [realize_classicalOr, realize_classicalNeg, Term.realize_var, ← hy,
          hNeg, hOr, hdes] using hcheck.2.2.1 y) ![x] (fun i ↦ i.elim0)
  refine ⟨mkClassicalHom hB (hdm_of_check e hAnd hOr hNeg hcheck.2.1) (paraSepFun hM P)
    (paraSepFun_neg hM P hdneg hem) (hor_sep B hB v₀ P hPmax hor_iff hem), ?_, ?_⟩
  · intro z hz; by_cases hnz : semNeg (LHom.id _) z ∈ P <;>
      simp only [mkClassicalHom_apply, paraSepFun, hz, hnz, ↓reduceIte]
    exacts [hhalf, oneVal_mem_designated M _ hM]
  · simp only [mkClassicalHom_apply, paraSepFun, hPmax.1.2, ↓reduceIte]
    exact zeroVal_notMem_designated M _ hM

/-- Strong-Kleene negated disjunction rule: `¬(x ∨ y) ∈ P ↔ ¬x ∈ P ∧ ¬y ∈ P`. -/
theorem filter_hnor_sk {M : classicalPropLang.LogicalMatrix.{0, 0, 0}}
    {Var : Type uV} [Infinite Var] {B : Type} [classicalPropLang.Structure B] {P : Set B}
    (hP : (M.logic Var).IsLogicFilter P) (e : ThreeVal ≃ M)
    {fAnd fOr : ThreeVal → ThreeVal → ThreeVal} {des : ThreeVal → Bool}
    (hAnd : ∀ x y, semAnd (LHom.id _) (e x) (e y) = e (fAnd x y))
    (hOr : ∀ x y, semOr (LHom.id _) (e x) (e y) = e (fOr x y))
    (hNeg : ∀ x, semNeg (LHom.id _) (e x) = e x.neg)
    (hdes : ∀ x, e x ∈ M.designated ↔ des x = true)
    (h1 : ∀ a b : ThreeVal, des (fOr a b).neg = true → des a.neg = true ∧ des b.neg = true)
    (h2 : ∀ a b : ThreeVal, des a.neg = true → des b.neg = true → des (fOr a b).neg = true)
    (x y : B) :
    semNeg (LHom.id _) (semOr (LHom.id _) x y) ∈ P ↔
      semNeg (LHom.id _) x ∈ P ∧ semNeg (LHom.id _) y ∈ P := by
  let t₀ : classicalPropLang.Term (Fin 2) := classicalNeg (Term.var 0)
  let t₁ : classicalPropLang.Term (Fin 2) := classicalNeg (Term.var 1)
  let tor : classicalPropLang.Term (Fin 2) := classicalNeg (classicalOr (Term.var 0) (Term.var 1))
  have ht₀ : t₀.realize ![x, y] = semNeg (LHom.id _) x := by
    simp only [t₀, realize_classicalNeg, Term.realize_var, Matrix.cons_val_zero]
  have ht₁ : t₁.realize ![x, y] = semNeg (LHom.id _) y := by
    simp only [t₁, realize_classicalNeg, Term.realize_var, Matrix.cons_val_one,
      Matrix.cons_val_zero]
  have htor : tor.realize ![x, y] = semNeg (LHom.id _) (semOr (LHom.id _) x y) := by
    simp only [tor, realize_classicalNeg, realize_classicalOr, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun h ↦ ⟨ht₀ ▸ filter_eval₁ hP e hAnd hOr hNeg hdes tor t₀
    (fun a b hab ↦ (h1 a b hab).1) (htor.symm ▸ h),
    ht₁ ▸ filter_eval₁ hP e hAnd hOr hNeg hdes tor t₁
    (fun a b hab ↦ (h1 a b hab).2) (htor.symm ▸ h)⟩,
    fun ⟨hx, hy⟩ ↦ htor ▸ filter_eval₂ hP e hAnd hOr hNeg hdes t₀ t₁ tor h2
      (ht₀.symm ▸ hx) (ht₁.symm ▸ hy)⟩

end Papers.arxiv_2502_08257
