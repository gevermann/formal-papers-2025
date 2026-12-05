module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuanglong Kan, Anthony W. Lin, "Certified
   Symbolic Finite Transducers: Formalization and Applications to String Analysis",
   arXiv:2504.07203, https://arxiv.org/abs/2504.07203. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07203.Intervals
public import Papers.arxiv_2504_07203.Product
import Mathlib.Data.Finset.Basic

/-! # Algorithmic Refinement of the SFT Product Operation

Formalizes Section 4.2 (Figures 7–11) of Kan and Lin,
*Certified Symbolic Finite Transducers: Formalization and Applications to String Analysis*
(`arXiv:2504.07203`).

## Main definitions

- `NRes`: nondeterministic refinement monad (`fail` / `res`, `PartialOrder`, `ret`, `spec`,
  `bind`, `foreach`), modeling Isabelle/HOL's `Refine_Monadic` framework.
- `prodsImp`, `subtransCompEps`, `subtransComp`, `transCompImp`, `productTImp`: the
  algorithmic refinement of `productT` via `FOREACH` loops (Figures 7–10).
- `IntervalSFT`, `IntervalSFA`, `IntervalESFA`, `productTIntervalImp`: interval-labeled
  algorithmic refinement using `nemptyIs (intersectIs α α')` (Section 4.1 & Figure 10).

## Main results

- `NRes.foreach_rule`, `NRes.foreach_eq_ret_of_invariant`: loop-invariant and exact
  total-correctness rules for nondeterministic `FOREACH` iteration over finite sets.
- `productTImp_unconstrained_fe_counterexample`: counterexample demonstrating that Figure 11
  (`productT_imp_correct`) fails without the prose specification of `fe` (`main.tex:535`).
- `productTImp_eq_ret`, `productTImp_correct`: repaired Lemma `productT_imp_correct`
  (Figure 11) with the `fe` specification (`main.tex:535`) and all 8 finiteness hypotheses.
- `productTIntervalImp_correct`: interval-level refinement proving canonical-form preservation
  and semantic equality with `productT` under `semIs`.
-/

public section

namespace Papers.arxiv_2504_07203

private theorem mem_sdiff_sdiff_singleton {α : Type*} {S it : Set α} {x : α}
    (hsub : it ⊆ S) (hmem : x ∈ it) (u : α) :
    u ∈ S \ (it \ {x}) ↔ u = x ∨ u ∈ S \ it := by
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨huS, hnot⟩
    by_cases hux : u = x
    · exact Or.inl hux
    · exact Or.inr ⟨huS, fun huit ↦ hnot ⟨huit, hux⟩⟩
  · rintro (rfl | ⟨huS, hun⟩)
    · exact ⟨hsub hmem, fun h ↦ h.2 rfl⟩
    · exact ⟨huS, fun h ↦ hun h.1⟩

/-! ## Nondeterministic Refinement Monad (`Refine_Monadic`) -/

/-- Nondeterministic result monad `NRes` modeling Isabelle/HOL's `Refine_Monadic` `nres`
datatype: `fail` is the top element (possible failure / nontermination) and `res s` represents
a non-failing computation whose possible return values form the set `s`. -/
public inductive NRes (α : Type*)
  | fail : NRes α
  | res (results : Set α) : NRes α

namespace NRes

variable {α β σ : Type*}

/-- Refinement ordering `c₁ ≤ c₂` on `NRes`: `fail` is top, and `res s₁ ≤ res s₂` iff
`s₁ ⊆ s₂`. -/
public def le : NRes α → NRes α → Prop
  | _, .fail => True
  | .fail, .res _ => False
  | .res s₁, .res s₂ => s₁ ⊆ s₂

/-- Partial order instance on `NRes α`. -/
public instance instPartialOrder : PartialOrder (NRes α) where
  le := NRes.le
  le_refl a := by cases a with | fail => trivial | res _ => exact Set.Subset.rfl
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c
    · trivial
    · exact False.elim hbc
    · exact False.elim hab
    · exact False.elim hab
    · trivial
    · exact False.elim hbc
    · trivial
    · exact Set.Subset.trans hab hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b
    · rfl
    · exact False.elim hab
    · exact False.elim hba
    · exact congrArg NRes.res (Set.Subset.antisymm hab hba)

/-- Deterministic return (`RETURN x`). -/
@[expose]
public def ret (x : α) : NRes α := .res {x}

/-- Specification (`SPEC P`): accepts any value satisfying `P`. -/
@[expose]
public def spec (P : α → Prop) : NRes α := .res { x | P x }

/-- Monadic bind (`>>=`) on `NRes`: fails if the first computation fails or any possible
intermediate result leads to failure; otherwise collects the union of all reachable outputs. -/
public noncomputable def bind (m : NRes α) (f : α → NRes β) : NRes β :=
  match m with
  | .fail => .fail
  | .res s => by
    classical
    exact if ∃ x ∈ s, f x = .fail then .fail
      else .res { y | ∃ x ∈ s, ∃ t, f x = .res t ∧ y ∈ t }

/-- `ret x ≤ spec P` holds iff `P x`. -/
public theorem ret_le_spec_iff (x : α) (P : α → Prop) :
    ret x ≤ spec P ↔ P x := by
  change ({x} : Set α) ⊆ { y | P y } ↔ P x
  simp

/-- `ret x` satisfies `spec (· = x)`. -/
public theorem ret_le_spec_eq (x : α) : ret x ≤ spec (· = x) :=
  (ret_le_spec_iff x (· = x)).mpr rfl

/-- Left unit law for `NRes.bind`. -/
public theorem bind_ret (x : α) (f : α → NRes β) :
    bind (ret x) f = f x := by
  classical
  simp only [bind, ret]
  cases hf : f x with
  | fail =>
    have hex : ∃ y ∈ ({x} : Set α), f y = .fail := ⟨x, Set.mem_singleton x, hf⟩
    simp only [hex, ↓reduceIte]
  | res t =>
    have hnot : ¬ ∃ y ∈ ({x} : Set α), f y = .fail := by
      rintro ⟨y, hy, hfy⟩
      rw [Set.mem_singleton_iff.mp hy, hf] at hfy
      cases hfy
    simp only [hnot, ↓reduceIte]
    congr 1
    ext z
    constructor
    · rintro ⟨y, hy, t', hfy, hz⟩
      rw [Set.mem_singleton_iff.mp hy, hf] at hfy
      injection hfy with ht
      exact ht ▸ hz
    · intro hz
      exact ⟨x, Set.mem_singleton x, t, hf, hz⟩

/-- Bind refinement rule: if `m ≤ spec P` and `f x ≤ spec Q` whenever `P x`, then
`bind m f ≤ spec Q`. -/
public theorem bind_le_spec {m : NRes α} {f : α → NRes β} {P : α → Prop} {Q : β → Prop}
    (hm : m ≤ spec P) (hf : ∀ x, P x → f x ≤ spec Q) :
    bind m f ≤ spec Q := by
  classical
  cases m with
  | fail => exact False.elim hm
  | res s =>
    have hs : s ⊆ { x | P x } := hm
    have hnot : ¬ ∃ x ∈ s, f x = .fail := by
      rintro ⟨x, hx, hfx⟩
      have hle := hf x (hs hx)
      rw [hfx] at hle
      exact hle
    simp only [bind, hnot, ↓reduceIte]
    intro y ⟨x, hx, t, hfx, hy⟩
    have hle := hf x (hs hx)
    rw [hfx] at hle
    exact hle hy

/-- Sequential monadic fold over a list of elements. -/
public noncomputable def foldM (f : α → σ → NRes σ) : σ → List α → NRes σ
  | acc, [] => ret acc
  | acc, x :: xs => bind (f x acc) (fun acc' ↦ foldM f acc' xs)

/-- Nondeterministic finite-set iteration `FOREACH S f acc₀` (Section 4.2, `Refine_Monadic`):
fails if `S` is infinite or any duplicate-free enumeration of `S` fails; otherwise collects
all results attainable across all duplicate-free enumerations of `S`. -/
public noncomputable def foreach (S : Set α) (f : α → σ → NRes σ) (acc₀ : σ) : NRes σ := by
  classical
  exact if S.Finite then
    if ∃ l : List α, l.Nodup ∧ { x | x ∈ l } = S ∧ foldM f acc₀ l = .fail then
      .fail
    else
      .res { y | ∃ l : List α, l.Nodup ∧ { x | x ∈ l } = S ∧
        ∃ t, foldM f acc₀ l = .res t ∧ y ∈ t }
  else .fail

private theorem set_cons_sdiff_singleton {x : α} {xs : List α} (hnd : x ∉ xs) :
    ({ y | y ∈ x :: xs } : Set α) \ {x} = { y | y ∈ xs } := by
  ext y
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, List.mem_cons, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | hy, hne⟩
    · exact False.elim (hne rfl)
    · exact hy
  · intro hy
    exact ⟨Or.inr hy, fun hEq ↦ hnd (hEq ▸ hy)⟩

private theorem foldM_le_spec_of_invariant {S : Set α} {f : α → σ → NRes σ}
    {I : Set α → σ → Prop}
    (hstep : ∀ it x acc, it ⊆ S → x ∈ it → I it acc → f x acc ≤ spec (I (it \ {x}))) :
    ∀ (l : List α) (acc : σ),
      l.Nodup → { x | x ∈ l } ⊆ S → I { x | x ∈ l } acc →
      foldM f acc l ≤ spec (I ∅)
  | [], acc, _, _, hI => by
    simp only [foldM]
    exact (ret_le_spec_iff acc (I ∅)).mpr (by simpa using hI)
  | x :: xs, acc, hnd, hsub, hI => by
    rw [List.nodup_cons] at hnd
    have hsub_xs : ({ y | y ∈ xs } : Set α) ⊆ S := fun y hy ↦ hsub (List.mem_cons_of_mem x hy)
    have hfx : f x acc ≤ spec (I { y | y ∈ xs }) := by
      rw [← set_cons_sdiff_singleton hnd.1]
      exact hstep _ x acc hsub List.mem_cons_self hI
    exact bind_le_spec hfx (fun acc' hI' ↦
      foldM_le_spec_of_invariant hstep xs acc' hnd.2 hsub_xs hI')

/-- Loop-invariant refinement rule `FOREACH_rule` (Isabelle `Refine_Monadic`). -/
public theorem foreach_rule {S : Set α} {f : α → σ → NRes σ} {acc₀ : σ}
    {I : Set α → σ → Prop}
    (hS : S.Finite) (hinit : I S acc₀)
    (hstep : ∀ it x acc, it ⊆ S → x ∈ it → I it acc → f x acc ≤ spec (I (it \ {x}))) :
    foreach S f acc₀ ≤ spec (I ∅) := by
  classical
  have hfold : ∀ l : List α, l.Nodup → { x | x ∈ l } = S → foldM f acc₀ l ≤ spec (I ∅) := by
    intro l hnd hEq
    exact foldM_le_spec_of_invariant hstep l acc₀ hnd (hEq ▸ Set.Subset.rfl) (hEq ▸ hinit)
  have hnofail : ¬ ∃ l : List α, l.Nodup ∧ { x | x ∈ l } = S ∧ foldM f acc₀ l = .fail := by
    rintro ⟨l, hnd, hEq, hfail⟩
    have hle := hfold l hnd hEq
    rw [hfail] at hle
    exact hle
  simp only [foreach, hS, hnofail, ↓reduceIte]
  intro y ⟨l, hnd, hEq, t, hres, hy⟩
  have hle := hfold l hnd hEq
  rw [hres] at hle
  exact hle hy

private theorem foldM_eq_ret_of_invariant {S : Set α} {f : α → σ → NRes σ}
    {I : Set α → σ → Prop}
    (hstep : ∀ it x acc, it ⊆ S → x ∈ it → I it acc →
      ∃ acc', f x acc = ret acc' ∧ I (it \ {x}) acc') :
    ∀ (l : List α) (acc : σ),
      l.Nodup → { x | x ∈ l } ⊆ S → I { x | x ∈ l } acc →
      ∃ acc', foldM f acc l = ret acc' ∧ I ∅ acc'
  | [], acc, _, _, hI => ⟨acc, rfl, by simpa using hI⟩
  | x :: xs, acc, hnd, hsub, hI => by
    rw [List.nodup_cons] at hnd
    have hsub_xs : ({ y | y ∈ xs } : Set α) ⊆ S := fun y hy ↦ hsub (List.mem_cons_of_mem x hy)
    rcases hstep _ x acc hsub List.mem_cons_self hI with ⟨acc₁, hfx, hI₁⟩
    rw [set_cons_sdiff_singleton hnd.1] at hI₁
    rcases foldM_eq_ret_of_invariant hstep xs acc₁ hnd.2 hsub_xs hI₁ with ⟨acc₂, hfold, hI₂⟩
    exact ⟨acc₂, by simp only [foldM, hfx, bind_ret, hfold], hI₂⟩

/-- Exact deterministic-outcome rule for `foreach`: when every step deterministically updates
an invariant `I` and `I ∅` uniquely pins down `target`, `foreach S f acc₀ = ret target`. -/
public theorem foreach_eq_ret_of_invariant {S : Set α} {f : α → σ → NRes σ} {acc₀ target : σ}
    {I : Set α → σ → Prop}
    (hS : S.Finite) (hinit : I S acc₀)
    (hstep : ∀ it x acc, it ⊆ S → x ∈ it → I it acc →
      ∃ acc', f x acc = ret acc' ∧ I (it \ {x}) acc')
    (huniq : ∀ acc, I ∅ acc → acc = target) :
    foreach S f acc₀ = ret target := by
  classical
  have hfold : ∀ l : List α, l.Nodup → { x | x ∈ l } = S → foldM f acc₀ l = ret target := by
    intro l hnd hEq
    rcases foldM_eq_ret_of_invariant hstep l acc₀ hnd (hEq ▸ Set.Subset.rfl) (hEq ▸ hinit) with
      ⟨acc', hret, hI'⟩
    rw [huniq acc' hI'] at hret
    exact hret
  have hnofail : ¬ ∃ l : List α, l.Nodup ∧ { x | x ∈ l } = S ∧ foldM f acc₀ l = .fail := by
    rintro ⟨l, hnd, hEq, hfail⟩
    rw [hfold l hnd hEq] at hfail
    cases hfail
  simp only [foreach, hS, hnofail, ↓reduceIte, ret]
  congr 1
  ext y
  constructor
  · rintro ⟨l, hnd, hEq, t, hres, hy⟩
    rw [hfold l hnd hEq] at hres
    injection hres with ht
    exact ht ▸ hy
  · intro hy
    rw [Set.mem_singleton_iff.mp hy]
    have hlist : { x | x ∈ hS.toFinset.toList } = S := by
      ext x
      simp [Set.Finite.mem_toFinset]
    exact ⟨hS.toFinset.toList, hS.toFinset.nodup_toList, hlist, {target},
      hfold _ hS.toFinset.nodup_toList hlist, Set.mem_singleton _⟩

end NRes

/-! ## Algorithmic Product Implementation (Figures 7–10) -/

/-- Cartesian product computation `prods_imp` via nested `FOREACH` loops
(Figure 8, `fig-def-prods_imp`). -/
public noncomputable def prodsImp {Q₁ Q₂ : Type*} (Q1 : Set Q₁) (Q2 : Set Q₂) :
    NRes (Set (Q₁ × Q₂)) :=
  NRes.foreach Q1 (fun q acc ↦
    NRes.bind (NRes.foreach Q2 (fun q' acc' ↦ NRes.ret (insert (q, q') acc')) ∅)
      (fun S ↦ NRes.ret (acc ∪ S))) ∅

private theorem prodsImp_inner_eq_ret {Q₁ Q₂ : Type*} (q : Q₁) {Q2 : Set Q₂} (h2 : Q2.Finite) :
    NRes.foreach Q2 (fun q' acc' ↦ NRes.ret (insert (q, q') acc')) ∅ =
      NRes.ret ({q} ×ˢ Q2) := by
  refine NRes.foreach_eq_ret_of_invariant (I := fun it acc ↦ acc = {q} ×ˢ (Q2 \ it))
    h2 (by simp) ?_ (by simp)
  intro it q' acc hsub hmem hacc
  refine ⟨insert (q, q') acc, rfl, ?_⟩
  rw [hacc]
  ext ⟨a, b⟩
  simp only [Set.mem_insert_iff, Prod.mk.injEq, Set.mem_prod, Set.mem_singleton_iff,
    mem_sdiff_sdiff_singleton hsub hmem]
  tauto

/-- Exactness of `prodsImp` on finite state sets. -/
public theorem prodsImp_eq_ret {Q₁ Q₂ : Type*} {Q1 : Set Q₁} {Q2 : Set Q₂}
    (h1 : Q1.Finite) (h2 : Q2.Finite) :
    prodsImp Q1 Q2 = NRes.ret (Q1 ×ˢ Q2) := by
  refine NRes.foreach_eq_ret_of_invariant (I := fun it acc ↦ acc = (Q1 \ it) ×ˢ Q2)
    h1 (by simp) ?_ (by simp)
  intro it q acc hsub hmem hacc
  rw [prodsImp_inner_eq_ret q h2, NRes.bind_ret]
  refine ⟨acc ∪ ({q} ×ˢ Q2), rfl, ?_⟩
  rw [hacc]
  ext ⟨a, b⟩
  simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
    mem_sdiff_sdiff_singleton hsub hmem]
  tauto

/-- Refinement specification for `prodsImp`. -/
public theorem prodsImp_correct {Q₁ Q₂ : Type*} {Q1 : Set Q₁} {Q2 : Set Q₂}
    (h1 : Q1.Finite) (h2 : Q2.Finite) :
    prodsImp Q1 Q2 ≤ NRes.spec (· = Q1 ×ˢ Q2) := by
  rw [prodsImp_eq_ret h1 h2]
  exact NRes.ret_le_spec_eq _

/-- Helper `subtrans_comp_ε` (Section 4.2, Figure 9): processes a single `ε`-input transition
`(q, (none, f), q')` of the SFT across all states `p' ∈ Q` of the SFA. -/
public noncomputable def subtransCompEps {Q₁ Q₂ α ι β : Type*}
    (M : ι → Tlabel α β) (q : Q₁) (f : ι) (q' : Q₁) (Q : Set Q₂)
    (D1 : SymLTS (Q₁ × Q₂) β) (D2 : Set ((Q₁ × Q₂) × (Q₁ × Q₂))) :
    NRes (SymLTS (Q₁ × Q₂) β × Set ((Q₁ × Q₂) × (Q₁ × Q₂))) :=
  NRes.foreach Q (fun p' acc ↦
    match M f none with
    | some S => NRes.ret (insert ((q, p'), S, (q', p')) acc.1, acc.2)
    | none => NRes.ret (acc.1, insert ((q, p'), (q', p')) acc.2)) (D1, D2)

/-- Helper `subtrans_comp` (Figure 10, `fig-def-subtrans_comp`): processes a single
symbol-labeled transition `(q, (some σ₁, f), q')` of the SFT across all transitions `T2` of
the SFA. -/
public noncomputable def subtransComp {Q₁ Q₂ α ι β : Type*}
    (M : ι → Tlabel α β) (q : Q₁) (σ₁ : Set α) (f : ι) (q' : Q₁)
    (F : Tlabel α β → Set α → Option (Set β))
    (fe : Tlabel α β → Set α → Bool)
    (T2 : SymLTS Q₂ α)
    (D1 : SymLTS (Q₁ × Q₂) β) (D2 : Set ((Q₁ × Q₂) × (Q₁ × Q₂))) :
    NRes (SymLTS (Q₁ × Q₂) β × Set ((Q₁ × Q₂) × (Q₁ × Q₂))) :=
  NRes.foreach T2 (fun t acc ↦ by
    classical
    exact if (σ₁ ∩ t.2.1).Nonempty then
      let D1' := match F (M f) (σ₁ ∩ t.2.1) with
        | some S => insert ((q, t.1), S, (q', t.2.2)) acc.1
        | none => acc.1
      let D2' := if fe (M f) (σ₁ ∩ t.2.1) then
        insert ((q, t.1), (q', t.2.2)) acc.2
        else acc.2
      NRes.ret (D1', D2')
    else NRes.ret acc) (D1, D2)

/-- Transition synchronization `trans_comp_imp` (Figure 9, `fig-def-prods-imp`): iterates over
SFT transitions `T1`, dispatching `none` guards to `subtransCompEps` (over state set `Q`) and
`some σ₁` guards to `subtransComp` (over transitions `T2`). -/
public noncomputable def transCompImp {Q₁ Q₂ α ι β : Type*}
    (M : ι → Tlabel α β)
    (F : Tlabel α β → Set α → Option (Set β))
    (fe : Tlabel α β → Set α → Bool)
    (T1 : LTTS Q₁ α ι) (T2 : SymLTS Q₂ α) (Q : Set Q₂) :
    NRes (SymLTS (Q₁ × Q₂) β × Set ((Q₁ × Q₂) × (Q₁ × Q₂))) :=
  NRes.foreach T1 (fun t acc ↦
    match t.2.1.1 with
    | none => subtransCompEps M t.1 t.2.1.2 t.2.2 Q acc.1 acc.2
    | some σ₁ => subtransComp M t.1 σ₁ t.2.1.2 t.2.2 F fe T2 acc.1 acc.2) (∅, ∅)

/-- Algorithmic product computation `productT_impl` (Figure 7, `fig-compute-nft-product`). -/
public noncomputable def productTImp {Q₁ Q₂ α ι β : Type*}
    (T : SFT Q₁ α ι β) (A : SFA Q₂ α)
    (F : Tlabel α β → Set α → Option (Set β))
    (fe : Tlabel α β → Set α → Bool) :
    NRes (eSFA (Q₁ × Q₂) β) :=
  NRes.bind (prodsImp T.states A.states) (fun Q ↦
    NRes.bind (transCompImp T.labelMap F fe T.trans A.trans A.states) (fun D ↦
      NRes.bind (prodsImp T.init A.init) (fun I ↦
        NRes.bind (prodsImp T.accept A.accept) (fun Acc ↦
          NRes.ret ⟨Q, D.1, D.2, I, Acc⟩))))

private def epsDelta1Of {Q₁ Q₂ α ι β : Type*}
    (M : ι → Tlabel α β) (q : Q₁) (f : ι) (q' : Q₁) (Q : Set Q₂) : SymLTS (Q₁ × Q₂) β :=
  { t | ∃ p' S, p' ∈ Q ∧ M f none = some S ∧ t = ((q, p'), S, (q', p')) }

private def epsDelta2Of {Q₁ Q₂ α ι β : Type*}
    (M : ι → Tlabel α β) (q : Q₁) (f : ι) (q' : Q₁) (Q : Set Q₂) :
    Set ((Q₁ × Q₂) × (Q₁ × Q₂)) :=
  { e | ∃ p', p' ∈ Q ∧ M f none = none ∧ e = ((q, p'), (q', p')) }

private def stdDelta1Of {Q₁ Q₂ α ι β : Type*}
    (M : ι → Tlabel α β) (q : Q₁) (σ₁ : Set α) (f : ι) (q' : Q₁)
    (F : Tlabel α β → Set α → Option (Set β)) (T2 : SymLTS Q₂ α) : SymLTS (Q₁ × Q₂) β :=
  { t | ∃ p' σ₂ r' S, (p', σ₂, r') ∈ T2 ∧ (σ₁ ∩ σ₂).Nonempty ∧
      F (M f) (σ₁ ∩ σ₂) = some S ∧ t = ((q, p'), S, (q', r')) }

private def stdDelta2Of {Q₁ Q₂ α ι β : Type*}
    (M : ι → Tlabel α β) (q : Q₁) (σ₁ : Set α) (f : ι) (q' : Q₁)
    (fe : Tlabel α β → Set α → Bool) (T2 : SymLTS Q₂ α) : Set ((Q₁ × Q₂) × (Q₁ × Q₂)) :=
  { e | ∃ p' σ₂ r', (p', σ₂, r') ∈ T2 ∧ (σ₁ ∩ σ₂).Nonempty ∧
      fe (M f) (σ₁ ∩ σ₂) = true ∧ e = ((q, p'), (q', r')) }

private theorem subtransCompEps_eq_ret {Q₁ Q₂ α ι β : Type*}
    (M : ι → Tlabel α β) (q : Q₁) (f : ι) (q' : Q₁) {Q : Set Q₂}
    (D1 : SymLTS (Q₁ × Q₂) β) (D2 : Set ((Q₁ × Q₂) × (Q₁ × Q₂)))
    (hQ : Q.Finite) :
    subtransCompEps M q f q' Q D1 D2 =
      NRes.ret (D1 ∪ epsDelta1Of M q f q' Q, D2 ∪ epsDelta2Of M q f q' Q) := by
  refine NRes.foreach_eq_ret_of_invariant
    (I := fun it acc ↦
      acc = (D1 ∪ epsDelta1Of M q f q' (Q \ it), D2 ∪ epsDelta2Of M q f q' (Q \ it)))
    hQ (by simp [epsDelta1Of, epsDelta2Of]) ?_ (by simp)
  intro it p' acc hsub hmem hacc
  have hsdiff := mem_sdiff_sdiff_singleton hsub hmem
  cases hM : M f none with
  | none =>
    refine ⟨(acc.1, insert ((q, p'), (q', p')) acc.2), rfl, ?_⟩
    rw [hacc]
    refine Prod.ext (by ext t; simp [epsDelta1Of, hM]) ?_
    ext e
    simp only [Set.mem_insert_iff, Set.mem_union, epsDelta2Of, Set.mem_ofPred_eq, hsdiff, hM,
      true_and]
    constructor
    · rintro (rfl | he | ⟨r, hr, rfl⟩)
      · exact Or.inr ⟨p', Or.inl rfl, rfl⟩
      · exact Or.inl he
      · exact Or.inr ⟨r, Or.inr hr, rfl⟩
    · rintro (he | ⟨r, rfl | hr, rfl⟩)
      · exact Or.inr (Or.inl he)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨r, hr, rfl⟩)
  | some S =>
    refine ⟨(insert ((q, p'), S, (q', p')) acc.1, acc.2), rfl, ?_⟩
    rw [hacc]
    refine Prod.ext ?_ (by ext e; simp [epsDelta2Of, hM])
    ext t
    simp only [Set.mem_insert_iff, Set.mem_union, epsDelta1Of, Set.mem_ofPred_eq, hsdiff, hM,
      Option.some.injEq]
    constructor
    · rintro (rfl | ht | ⟨r, S', hr, rfl, rfl⟩)
      · exact Or.inr ⟨p', S, Or.inl rfl, rfl, rfl⟩
      · exact Or.inl ht
      · exact Or.inr ⟨r, S, Or.inr hr, rfl, rfl⟩
    · rintro (ht | ⟨r, S', rfl | hr, rfl, rfl⟩)
      · exact Or.inr (Or.inl ht)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨r, S, hr, rfl, rfl⟩)

private theorem subtransComp_eq_ret {Q₁ Q₂ α ι β : Type*}
    (M : ι → Tlabel α β) (q : Q₁) (σ₁ : Set α) (f : ι) (q' : Q₁)
    (F : Tlabel α β → Set α → Option (Set β))
    (fe : Tlabel α β → Set α → Bool)
    {T2 : SymLTS Q₂ α}
    (D1 : SymLTS (Q₁ × Q₂) β) (D2 : Set ((Q₁ × Q₂) × (Q₁ × Q₂)))
    (hT2 : T2.Finite) :
    subtransComp M q σ₁ f q' F fe T2 D1 D2 =
      NRes.ret (D1 ∪ stdDelta1Of M q σ₁ f q' F T2, D2 ∪ stdDelta2Of M q σ₁ f q' fe T2) := by
  classical
  refine NRes.foreach_eq_ret_of_invariant
    (I := fun it acc ↦
      acc = (D1 ∪ stdDelta1Of M q σ₁ f q' F (T2 \ it),
             D2 ∪ stdDelta2Of M q σ₁ f q' fe (T2 \ it)))
    hT2 (by simp [stdDelta1Of, stdDelta2Of]) ?_ (by simp)
  intro it t acc hsub hmem hacc
  rcases t with ⟨p', σ₂, r'⟩
  have hsdiff := mem_sdiff_sdiff_singleton hsub hmem
  by_cases hne : (σ₁ ∩ σ₂).Nonempty
  · simp only [hne, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [hacc]
    refine Prod.ext ?_ ?_
    · ext x
      cases hF : F (M f) (σ₁ ∩ σ₂) with
      | none =>
        simp only [Set.mem_union, stdDelta1Of, Set.mem_ofPred_eq, hsdiff]
        constructor
        · rintro (hx | ⟨a, s, b, S, hmem', hne', hF', rfl⟩)
          · exact Or.inl hx
          · exact Or.inr ⟨a, s, b, S, Or.inr hmem', hne', hF', rfl⟩
        · rintro (hx | ⟨a, s, b, S, hEq | hmem', hne', hF', rfl⟩)
          · exact Or.inl hx
          · cases hEq; rw [hF] at hF'; cases hF'
          · exact Or.inr ⟨a, s, b, S, hmem', hne', hF', rfl⟩
      | some S₀ =>
        simp only [Set.mem_insert_iff, Set.mem_union, stdDelta1Of, Set.mem_ofPred_eq, hsdiff]
        constructor
        · rintro (rfl | hx | ⟨a, s, b, S, hmem', hne', hF', rfl⟩)
          · exact Or.inr ⟨p', σ₂, r', S₀, Or.inl rfl, hne, hF, rfl⟩
          · exact Or.inl hx
          · exact Or.inr ⟨a, s, b, S, Or.inr hmem', hne', hF', rfl⟩
        · rintro (hx | ⟨a, s, b, S, hEq | hmem', hne', hF', rfl⟩)
          · exact Or.inr (Or.inl hx)
          · cases hEq; rw [hF] at hF'; cases hF'; exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨a, s, b, S, hmem', hne', hF', rfl⟩)
    · ext e
      cases hfe : fe (M f) (σ₁ ∩ σ₂) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_union, stdDelta2Of, Set.mem_ofPred_eq,
          hsdiff]
        constructor
        · rintro (he | ⟨a, s, b, hmem', hne', hfe', rfl⟩)
          · exact Or.inl he
          · exact Or.inr ⟨a, s, b, Or.inr hmem', hne', hfe', rfl⟩
        · rintro (he | ⟨a, s, b, hEq | hmem', hne', hfe', rfl⟩)
          · exact Or.inl he
          · cases hEq; rw [hfe] at hfe'; cases hfe'
          · exact Or.inr ⟨a, s, b, hmem', hne', hfe', rfl⟩
      | true =>
        simp only [↓reduceIte, Set.mem_insert_iff, Set.mem_union, stdDelta2Of, Set.mem_ofPred_eq,
          hsdiff]
        constructor
        · rintro (rfl | he | ⟨a, s, b, hmem', hne', hfe', rfl⟩)
          · exact Or.inr ⟨p', σ₂, r', Or.inl rfl, hne, hfe, rfl⟩
          · exact Or.inl he
          · exact Or.inr ⟨a, s, b, Or.inr hmem', hne', hfe', rfl⟩
        · rintro (he | ⟨a, s, b, hEq | hmem', hne', hfe', rfl⟩)
          · exact Or.inr (Or.inl he)
          · cases hEq; exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨a, s, b, hmem', hne', hfe', rfl⟩)
  · simp only [hne, ↓reduceIte]
    refine ⟨acc, rfl, ?_⟩
    rw [hacc]
    refine Prod.ext ?_ ?_
    · ext x
      simp only [Set.mem_union, stdDelta1Of, Set.mem_ofPred_eq, hsdiff]
      constructor
      · rintro (hx | ⟨a, s, b, S, hmem', hne', hF', rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨a, s, b, S, Or.inr hmem', hne', hF', rfl⟩
      · rintro (hx | ⟨a, s, b, S, hEq | hmem', hne', hF', rfl⟩)
        · exact Or.inl hx
        · cases hEq; exact False.elim (hne hne')
        · exact Or.inr ⟨a, s, b, S, hmem', hne', hF', rfl⟩
    · ext e
      simp only [Set.mem_union, stdDelta2Of, Set.mem_ofPred_eq, hsdiff]
      constructor
      · rintro (he | ⟨a, s, b, hmem', hne', hfe', rfl⟩)
        · exact Or.inl he
        · exact Or.inr ⟨a, s, b, Or.inr hmem', hne', hfe', rfl⟩
      · rintro (he | ⟨a, s, b, hEq | hmem', hne', hfe', rfl⟩)
        · exact Or.inl he
        · cases hEq; exact False.elim (hne hne')
        · exact Or.inr ⟨a, s, b, hmem', hne', hfe', rfl⟩

private def transDelta1Of {Q₁ Q₂ α ι β : Type*}
    (M : ι → Tlabel α β)
    (F : Tlabel α β → Set α → Option (Set β))
    (T1 : LTTS Q₁ α ι) (T2 : SymLTS Q₂ α) (Q : Set Q₂) : SymLTS (Q₁ × Q₂) β :=
  { t | ∃ p p' q f S, p' ∈ Q ∧ (p, (none, f), q) ∈ T1 ∧ M f none = some S ∧
      t = ((p, p'), S, (q, p')) } ∪
  { t | ∃ p p' q σ₁ σ₂ q' f S,
      (p, (some σ₁, f), q) ∈ T1 ∧ (p', σ₂, q') ∈ T2 ∧
      (σ₁ ∩ σ₂).Nonempty ∧ F (M f) (σ₁ ∩ σ₂) = some S ∧ t = ((p, p'), S, (q, q')) }

private def transDelta2Of {Q₁ Q₂ α ι β : Type*}
    (M : ι → Tlabel α β)
    (fe : Tlabel α β → Set α → Bool)
    (T1 : LTTS Q₁ α ι) (T2 : SymLTS Q₂ α) (Q : Set Q₂) : Set ((Q₁ × Q₂) × (Q₁ × Q₂)) :=
  { e | ∃ p p' q f, p' ∈ Q ∧ (p, (none, f), q) ∈ T1 ∧ M f none = none ∧
      e = ((p, p'), (q, p')) } ∪
  { e | ∃ p p' q σ₁ σ₂ q' f,
      (p, (some σ₁, f), q) ∈ T1 ∧ (p', σ₂, q') ∈ T2 ∧
      (σ₁ ∩ σ₂).Nonempty ∧ fe (M f) (σ₁ ∩ σ₂) = true ∧ e = ((p, p'), (q, q')) }

private theorem transCompImp_eq_ret {Q₁ Q₂ α ι β : Type*}
    (M : ι → Tlabel α β)
    (F : Tlabel α β → Set α → Option (Set β))
    (fe : Tlabel α β → Set α → Bool)
    {T1 : LTTS Q₁ α ι} {T2 : SymLTS Q₂ α} {Q : Set Q₂}
    (hT1 : T1.Finite) (hT2 : T2.Finite) (hQ : Q.Finite) :
    transCompImp M F fe T1 T2 Q =
      NRes.ret (transDelta1Of M F T1 T2 Q, transDelta2Of M fe T1 T2 Q) := by
  refine NRes.foreach_eq_ret_of_invariant
    (I := fun it acc ↦
      acc = (transDelta1Of M F (T1 \ it) T2 Q, transDelta2Of M fe (T1 \ it) T2 Q))
    hT1 (by simp [transDelta1Of, transDelta2Of]) ?_ (by simp)
  intro it t acc hsub hmem hacc
  rcases t with ⟨q, ⟨g, f⟩, q'⟩
  have hsdiff := mem_sdiff_sdiff_singleton hsub hmem
  cases g with
  | none =>
    dsimp only
    rw [subtransCompEps_eq_ret M q f q' acc.1 acc.2 hQ]
    refine ⟨_, rfl, ?_⟩
    rw [hacc]
    refine Prod.ext ?_ ?_
    · ext x
      simp only [Set.mem_union, transDelta1Of, epsDelta1Of, Set.mem_ofPred_eq, hsdiff]
      constructor
      · rintro ((⟨p, p', r, i, S, hp', ht, hM, rfl⟩ |
            ⟨p, p', r, σ₁, σ₂, r', i, S, ht, ha, hne, hF, rfl⟩) |
            ⟨p', S, hp', hM, rfl⟩)
        · exact Or.inl ⟨p, p', r, i, S, hp', Or.inr ht, hM, rfl⟩
        · exact Or.inr ⟨p, p', r, σ₁, σ₂, r', i, S, Or.inr ht, ha, hne, hF, rfl⟩
        · exact Or.inl ⟨q, p', q', f, S, hp', Or.inl rfl, hM, rfl⟩
      · rintro (⟨p, p', r, i, S, hp', hEq | ht, hM, rfl⟩ |
            ⟨p, p', r, σ₁, σ₂, r', i, S, hEq | ht, ha, hne, hF, rfl⟩)
        · cases hEq; exact Or.inr ⟨p', S, hp', hM, rfl⟩
        · exact Or.inl (Or.inl ⟨p, p', r, i, S, hp', ht, hM, rfl⟩)
        · cases hEq
        · exact Or.inl (Or.inr ⟨p, p', r, σ₁, σ₂, r', i, S, ht, ha, hne, hF, rfl⟩)
    · ext e
      simp only [Set.mem_union, transDelta2Of, epsDelta2Of, Set.mem_ofPred_eq, hsdiff]
      constructor
      · rintro ((⟨p, p', r, i, hp', ht, hM, rfl⟩ |
            ⟨p, p', r, σ₁, σ₂, r', i, ht, ha, hne, hfe, rfl⟩) |
            ⟨p', hp', hM, rfl⟩)
        · exact Or.inl ⟨p, p', r, i, hp', Or.inr ht, hM, rfl⟩
        · exact Or.inr ⟨p, p', r, σ₁, σ₂, r', i, Or.inr ht, ha, hne, hfe, rfl⟩
        · exact Or.inl ⟨q, p', q', f, hp', Or.inl rfl, hM, rfl⟩
      · rintro (⟨p, p', r, i, hp', hEq | ht, hM, rfl⟩ |
            ⟨p, p', r, σ₁, σ₂, r', i, hEq | ht, ha, hne, hfe, rfl⟩)
        · cases hEq; exact Or.inr ⟨p', hp', hM, rfl⟩
        · exact Or.inl (Or.inl ⟨p, p', r, i, hp', ht, hM, rfl⟩)
        · cases hEq
        · exact Or.inl (Or.inr ⟨p, p', r, σ₁, σ₂, r', i, ht, ha, hne, hfe, rfl⟩)
  | some σ₁ =>
    dsimp only
    rw [subtransComp_eq_ret M q σ₁ f q' F fe acc.1 acc.2 hT2]
    refine ⟨_, rfl, ?_⟩
    rw [hacc]
    refine Prod.ext ?_ ?_
    · ext x
      simp only [Set.mem_union, transDelta1Of, stdDelta1Of, Set.mem_ofPred_eq, hsdiff]
      constructor
      · rintro ((⟨p, p', r, i, S, hp', ht, hM, rfl⟩ |
            ⟨p, p', r, s₁, s₂, r', i, S, ht, ha, hne, hF, rfl⟩) |
            ⟨p', s₂, r', S, ha, hne, hF, rfl⟩)
        · exact Or.inl ⟨p, p', r, i, S, hp', Or.inr ht, hM, rfl⟩
        · exact Or.inr ⟨p, p', r, s₁, s₂, r', i, S, Or.inr ht, ha, hne, hF, rfl⟩
        · exact Or.inr ⟨q, p', q', σ₁, s₂, r', f, S, Or.inl rfl, ha, hne, hF, rfl⟩
      · rintro (⟨p, p', r, i, S, hp', hEq | ht, hM, rfl⟩ |
            ⟨p, p', r, s₁, s₂, r', i, S, hEq | ht, ha, hne, hF, rfl⟩)
        · cases hEq
        · exact Or.inl (Or.inl ⟨p, p', r, i, S, hp', ht, hM, rfl⟩)
        · cases hEq; exact Or.inr ⟨p', s₂, r', S, ha, hne, hF, rfl⟩
        · exact Or.inl (Or.inr ⟨p, p', r, s₁, s₂, r', i, S, ht, ha, hne, hF, rfl⟩)
    · ext e
      simp only [Set.mem_union, transDelta2Of, stdDelta2Of, Set.mem_ofPred_eq, hsdiff]
      constructor
      · rintro ((⟨p, p', r, i, hp', ht, hM, rfl⟩ |
            ⟨p, p', r, s₁, s₂, r', i, ht, ha, hne, hfe, rfl⟩) |
            ⟨p', s₂, r', ha, hne, hfe, rfl⟩)
        · exact Or.inl ⟨p, p', r, i, hp', Or.inr ht, hM, rfl⟩
        · exact Or.inr ⟨p, p', r, s₁, s₂, r', i, Or.inr ht, ha, hne, hfe, rfl⟩
        · exact Or.inr ⟨q, p', q', σ₁, s₂, r', f, Or.inl rfl, ha, hne, hfe, rfl⟩
      · rintro (⟨p, p', r, i, hp', hEq | ht, hM, rfl⟩ |
            ⟨p, p', r, s₁, s₂, r', i, hEq | ht, ha, hne, hfe, rfl⟩)
        · cases hEq
        · exact Or.inl (Or.inl ⟨p, p', r, i, hp', ht, hM, rfl⟩)
        · cases hEq; exact Or.inr ⟨p', s₂, r', ha, hne, hfe, rfl⟩
        · exact Or.inl (Or.inr ⟨p, p', r, s₁, s₂, r', i, ht, ha, hne, hfe, rfl⟩)

/-! ## Counterexample & Repaired Lemma `productT_imp_correct` (Figure 11) -/

/-- **Counterexample to literal Figure 11 (`productT_imp_correct`, `main.tex:541–550`) without
the prose specification of `fe` (`main.tex:535`)**:
there exist well-formed, finite `T` and `A` satisfying all 8 finiteness hypotheses of Figure 11
and a predicate `fe` such that `productTImp T A liftOutput fe ≤ spec (· = productT T A liftOutput)`
is false. -/
public theorem productTImp_unconstrained_fe_counterexample :
    ∃ (T : SFT (Fin 2) Char Unit Char) (A : SFA (Fin 2) Char)
      (fe : Tlabel Char Char → Set Char → Bool),
      T.WellFormed ∧ A.WellFormed ∧
      T.trans.Finite ∧ A.trans.Finite ∧ A.states.Finite ∧ T.states.Finite ∧
      A.init.Finite ∧ T.init.Finite ∧ A.accept.Finite ∧ T.accept.Finite ∧
      ¬ (productTImp T A liftOutput fe ≤ NRes.spec (· = productT T A liftOutput)) := by
  let T : SFT (Fin 2) Char Unit Char :=
    { states := Set.univ
      trans := { (0, (some {'a'}, ()), 1) }
      init := {0}
      accept := {1}
      labelMap := fun _ aOpt ↦ aOpt.map (fun _ ↦ {'b'}) }
  let A : SFA (Fin 2) Char :=
    { states := Set.univ
      trans := { (0, {'a'}, 1) }
      init := {0}
      accept := {1} }
  let fe : Tlabel Char Char → Set Char → Bool := fun _ _ ↦ true
  have hT : T.WellFormed :=
    ⟨Set.subset_univ _, Set.subset_univ _, fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩
  have hA : A.WellFormed :=
    ⟨Set.subset_univ _, Set.subset_univ _, fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩
  have hTT : T.trans.Finite := Set.finite_singleton _
  have hTA : A.trans.Finite := Set.finite_singleton _
  have hQ : A.states.Finite := Set.finite_univ
  have hTQ : T.states.Finite := Set.finite_univ
  have hI : A.init.Finite := Set.finite_singleton _
  have hTI : T.init.Finite := Set.finite_singleton _
  have hF : A.accept.Finite := Set.finite_singleton _
  have hTF : T.accept.Finite := Set.finite_singleton _
  refine ⟨T, A, fe, hT, hA, hTT, hTA, hQ, hTQ, hI, hTI, hF, hTF, ?_⟩
  intro hle
  have hcalc : productTImp T A liftOutput fe =
      NRes.ret ⟨T.states ×ˢ A.states,
        transDelta1Of T.labelMap liftOutput T.trans A.trans A.states,
        transDelta2Of T.labelMap fe T.trans A.trans A.states,
        T.init ×ˢ A.init, T.accept ×ˢ A.accept⟩ := by
    simp only [productTImp, prodsImp_eq_ret hTQ hQ, prodsImp_eq_ret hTI hI,
      prodsImp_eq_ret hTF hF, transCompImp_eq_ret T.labelMap liftOutput fe hTT hTA hQ,
      NRes.bind_ret]
  rw [hcalc, NRes.ret_le_spec_iff] at hle
  have heps : ((0, 0), (1, 1)) ∈
      transDelta2Of T.labelMap fe T.trans A.trans A.states := by
    refine Or.inr ⟨0, 0, 1, {'a'}, {'a'}, 1, (), Set.mem_singleton _, Set.mem_singleton _,
      ⟨'a', Set.mem_singleton 'a', Set.mem_singleton 'a'⟩, rfl, rfl⟩
  have heps_eq : transDelta2Of T.labelMap fe T.trans A.trans A.states =
      (productT T A liftOutput).epsTrans := congrArg eSFA.epsTrans hle
  rw [heps_eq, productT_epsTrans] at heps
  rcases heps with
    ⟨p, p', q, f, _, ht, _, _⟩ |
    ⟨p, p', q, σ₁, σ₂, q', f, ht, _, _, ⟨x, _, hnone⟩, _⟩
  · simp [T] at ht
  · simp [T] at hnone

/-- Exact deterministic equality for `productTImp` under the 8 finiteness assumptions of
Figure 11 and the prose specification `hfe` of `fe` (`main.tex:535`). -/
public theorem productTImp_eq_ret {Q₁ Q₂ α ι β : Type*}
    (T : SFT Q₁ α ι β) (A : SFA Q₂ α)
    (F : Tlabel α β → Set α → Option (Set β))
    (fe : Tlabel α β → Set α → Bool)
    (hTT : T.trans.Finite) (hTA : A.trans.Finite)
    (hQ : A.states.Finite) (hTQ : T.states.Finite)
    (hI : A.init.Finite) (hTI : T.init.Finite)
    (hF : A.accept.Finite) (hTF : T.accept.Finite)
    (hfe : ∀ f s, fe f s = true ↔ ∃ x ∈ s, f (some x) = none) :
    productTImp T A F fe = NRes.ret (productT T A F) := by
  simp only [productTImp, prodsImp_eq_ret hTQ hQ, prodsImp_eq_ret hTI hI,
    prodsImp_eq_ret hTF hF, transCompImp_eq_ret T.labelMap F fe hTT hTA hQ,
    NRes.bind_ret]
  congr 1
  refine eSFA.ext ?_ ?_ ?_ ?_ ?_
  · exact (productT_states T A F).symm
  · exact (productT_trans T A F).symm
  · rw [productT_epsTrans]
    simp only [transDelta2Of, hfe]
  · exact (productT_init T A F).symm
  · exact (productT_accept T A F).symm

/-- **Repaired Lemma `productT_imp_correct`** (Figure 11, `fig-def-productT_imp_correct`,
incorporating the prose specification of `fe` from `main.tex:535`):
under the 8 finiteness hypotheses and `hfe`, `productTImp T A F fe` refines
`SPEC (· = productT T A F)`. -/
public theorem productTImp_correct {Q₁ Q₂ α ι β : Type*}
    (T : SFT Q₁ α ι β) (A : SFA Q₂ α)
    (F : Tlabel α β → Set α → Option (Set β))
    (fe : Tlabel α β → Set α → Bool)
    (hTT : T.trans.Finite) (hTA : A.trans.Finite)
    (hQ : A.states.Finite) (hTQ : T.states.Finite)
    (hI : A.init.Finite) (hTI : T.init.Finite)
    (hF : A.accept.Finite) (hTF : T.accept.Finite)
    (hfe : ∀ f s, fe f s = true ↔ ∃ x ∈ s, f (some x) = none) :
    productTImp T A F fe ≤ NRes.spec (· = productT T A F) := by
  rw [productTImp_eq_ret T A F fe hTT hTA hQ hTQ hI hTI hF hTF hfe]
  exact NRes.ret_le_spec_eq _

/-- Non-degenerate joint-hypothesis witness for `productTImp_correct` on finite 2-state
transducer and automaton with explicit `fe` satisfying `hfe`. -/
public theorem productTImp_correct_witness :
    ∃ (T : SFT (Fin 2) Char (Fin 2) Char) (A : SFA (Fin 2) Char)
      (fe : Tlabel Char Char → Set Char → Bool),
      T.trans.Finite ∧ A.trans.Finite ∧ A.states.Finite ∧ T.states.Finite ∧
      A.init.Finite ∧ T.init.Finite ∧ A.accept.Finite ∧ T.accept.Finite ∧
      (∀ f s, fe f s = true ↔ ∃ x ∈ s, f (some x) = none) ∧
      productTImp T A liftOutput fe = NRes.ret (productT T A liftOutput) := by
  classical
  let T : SFT (Fin 2) Char (Fin 2) Char :=
    { states := Set.univ
      trans := { (0, (some {'a', 'b'}, 0), 1), (1, (none, 1), 1) }
      init := {0}
      accept := {1}
      labelMap := fun i aOpt ↦
        match i with
        | ⟨0, _⟩ => match aOpt with | some 'a' => some {'X'} | _ => none
        | ⟨1, _⟩ => match aOpt with | none => some {'Y'} | some _ => none }
  let A : SFA (Fin 2) Char :=
    { states := Set.univ
      trans := { (0, {'a', 'b'}, 1) }
      init := {0}
      accept := {1} }
  let fe : Tlabel Char Char → Set Char → Bool :=
    fun f s ↦ decide (∃ x ∈ s, f (some x) = none)
  have hfe : ∀ f s, fe f s = true ↔ ∃ x ∈ s, f (some x) = none := fun f s ↦ by simp [fe]
  have hTT : T.trans.Finite := (Set.finite_singleton _).union (Set.finite_singleton _)
  have hTA : A.trans.Finite := Set.finite_singleton _
  have hQ : A.states.Finite := Set.finite_univ
  have hTQ : T.states.Finite := Set.finite_univ
  have hI : A.init.Finite := Set.finite_singleton _
  have hTI : T.init.Finite := Set.finite_singleton _
  have hF : A.accept.Finite := Set.finite_singleton _
  have hTF : T.accept.Finite := Set.finite_singleton _
  exact ⟨T, A, fe, hTT, hTA, hQ, hTQ, hI, hTI, hF, hTF, hfe,
    productTImp_eq_ret T A liftOutput fe hTT hTA hQ hTQ hI hTI hF hTF hfe⟩

/-! ## Interval-Level Algorithmic Refinement (Section 4.1 + Figure 10) -/

/-- Interval-labeled Symbolic Finite Transducer whose input guards are interval lists and whose
`ε`-input outputs are represented by optional interval lists. -/
@[ext]
public structure IntervalSFT (Q α ι β : Type*) where
  /-- State set. -/
  states : Set Q
  /-- Interval-guarded transitions `(p, (guard?, f), q)`. -/
  trans : Set (Q × (Option (IntervalList α) × ι) × Q)
  /-- Initial states. -/
  init : Set Q
  /-- Accepting states. -/
  accept : Set Q
  /-- Semantic output function map `M_t`. -/
  labelMap : ι → Tlabel α β
  /-- Concrete interval representation of `labelMap f none`. -/
  epsOut : ι → Option (IntervalList β)

/-- Interval-labeled Symbolic Finite Automaton. -/
@[ext]
public structure IntervalSFA (Q α : Type*) where
  /-- State set. -/
  states : Set Q
  /-- Interval-labeled transitions. -/
  trans : Set (Q × IntervalList α × Q)
  /-- Initial states. -/
  init : Set Q
  /-- Accepting states. -/
  accept : Set Q

/-- Interval-labeled `ε`-Symbolic Finite Automaton. -/
@[ext]
public structure IntervalESFA (Q β : Type*) where
  /-- State set. -/
  states : Set Q
  /-- Interval-labeled transitions. -/
  trans : Set (Q × IntervalList β × Q)
  /-- Epsilon transitions. -/
  epsTrans : Set (Q × Q)
  /-- Initial states. -/
  init : Set Q
  /-- Accepting states. -/
  accept : Set Q

/-- Semantic interpretation of an `IntervalSFT` as a set-based `SFT` via `semIs`. -/
@[expose, simps]
public def IntervalSFT.toSFT {Q α ι β : Type*} [Preorder α] (T : IntervalSFT Q α ι β) :
    SFT Q α ι β where
  states := T.states
  trans := (fun t ↦ (t.1, (t.2.1.1.map semIs, t.2.1.2), t.2.2)) '' T.trans
  init := T.init
  accept := T.accept
  labelMap := T.labelMap

/-- Semantic interpretation of an `IntervalSFA` as a set-based `SFA` via `semIs`. -/
@[expose, simps]
public def IntervalSFA.toSFA {Q α : Type*} [Preorder α] (A : IntervalSFA Q α) :
    SFA Q α where
  states := A.states
  trans := (fun t ↦ (t.1, semIs t.2.1, t.2.2)) '' A.trans
  init := A.init
  accept := A.accept

/-- Semantic interpretation of an `IntervalESFA` as a set-based `eSFA` via `semIs`. -/
@[expose, simps]
public def IntervalESFA.toESFA {Q β : Type*} [Preorder β] (E : IntervalESFA Q β) :
    eSFA Q β where
  states := E.states
  trans := (fun t ↦ (t.1, semIs t.2.1, t.2.2)) '' E.trans
  epsTrans := E.epsTrans
  init := E.init
  accept := E.accept

/-- Canonical-form invariant for an `IntervalSFT`: every input guard and `ε`-output interval
list is canonical. -/
@[expose]
public def IntervalSFT.AllCanonical {Q α ι β : Type*} [LinearOrder α] [LinearOrder β]
    (T : IntervalSFT Q α ι β) : Prop :=
  (∀ p l f q, (p, (some l, f), q) ∈ T.trans → Canonical l) ∧
  (∀ f l, T.epsOut f = some l → Canonical l)

/-- Characterization of `IntervalSFT.AllCanonical`. -/
public theorem IntervalSFT.allCanonical_iff {Q α ι β : Type*} [LinearOrder α] [LinearOrder β]
    (T : IntervalSFT Q α ι β) :
    T.AllCanonical ↔
      (∀ p l f q, (p, (some l, f), q) ∈ T.trans → Canonical l) ∧
      (∀ f l, T.epsOut f = some l → Canonical l) :=
  Iff.rfl

/-- Canonical-form invariant for an `IntervalSFA`: every transition label is canonical. -/
@[expose]
public def IntervalSFA.AllCanonical {Q α : Type*} [LinearOrder α]
    (A : IntervalSFA Q α) : Prop :=
  ∀ p l q, (p, l, q) ∈ A.trans → Canonical l

/-- Characterization of `IntervalSFA.AllCanonical`. -/
public theorem IntervalSFA.allCanonical_iff {Q α : Type*} [LinearOrder α]
    (A : IntervalSFA Q α) :
    A.AllCanonical ↔ ∀ p l q, (p, l, q) ∈ A.trans → Canonical l :=
  Iff.rfl

/-- Canonical-form invariant for an `IntervalESFA`: every transition label is canonical. -/
@[expose]
public def IntervalESFA.AllCanonical {Q β : Type*} [LinearOrder β]
    (E : IntervalESFA Q β) : Prop :=
  ∀ p l q, (p, l, q) ∈ E.trans → Canonical l

/-- Characterization of `IntervalESFA.AllCanonical`. -/
public theorem IntervalESFA.allCanonical_iff {Q β : Type*} [LinearOrder β]
    (E : IntervalESFA Q β) :
    E.AllCanonical ↔ ∀ p l q, (p, l, q) ∈ E.trans → Canonical l :=
  Iff.rfl

/-- Interval-level `ε`-transition synchronization helper. -/
public noncomputable def subtransCompEpsInterval {Q₁ Q₂ ι β : Type*}
    (epsOut : ι → Option (IntervalList β)) (q : Q₁) (f : ι) (q' : Q₁) (Q : Set Q₂)
    (D1 : Set ((Q₁ × Q₂) × IntervalList β × (Q₁ × Q₂)))
    (D2 : Set ((Q₁ × Q₂) × (Q₁ × Q₂))) :
    NRes (Set ((Q₁ × Q₂) × IntervalList β × (Q₁ × Q₂)) × Set ((Q₁ × Q₂) × (Q₁ × Q₂))) :=
  NRes.foreach Q (fun p' acc ↦
    match epsOut f with
    | some l => NRes.ret (insert ((q, p'), l, (q', p')) acc.1, acc.2)
    | none => NRes.ret (acc.1, insert ((q, p'), (q', p')) acc.2)) (D1, D2)

/-- Interval-level `subtrans_comp` directly using `nemptyIs (intersectIs α α')`
(Figure 10, `fig-def-subtrans_comp`). -/
public noncomputable def subtransCompInterval {Q₁ Q₂ α ι β : Type*} [LinearOrder α]
    (q : Q₁) (l₁ : IntervalList α) (f : ι) (q' : Q₁)
    (Fint : ι → IntervalList α → Option (IntervalList β))
    (feint : ι → IntervalList α → Bool)
    (T2 : Set (Q₂ × IntervalList α × Q₂))
    (D1 : Set ((Q₁ × Q₂) × IntervalList β × (Q₁ × Q₂)))
    (D2 : Set ((Q₁ × Q₂) × (Q₁ × Q₂))) :
    NRes (Set ((Q₁ × Q₂) × IntervalList β × (Q₁ × Q₂)) × Set ((Q₁ × Q₂) × (Q₁ × Q₂))) :=
  NRes.foreach T2 (fun t acc ↦
    let inter := intersectIs l₁ t.2.1
    if nemptyIs inter then
      let D1' := match Fint f inter with
        | some outL => insert ((q, t.1), outL, (q', t.2.2)) acc.1
        | none => acc.1
      let D2' := if feint f inter then
        insert ((q, t.1), (q', t.2.2)) acc.2
        else acc.2
      NRes.ret (D1', D2')
    else NRes.ret acc) (D1, D2)

/-- Interval-level `trans_comp_imp` (Figure 9 + Figure 10). -/
public noncomputable def transCompIntervalImp {Q₁ Q₂ α ι β : Type*} [LinearOrder α]
    (epsOut : ι → Option (IntervalList β))
    (Fint : ι → IntervalList α → Option (IntervalList β))
    (feint : ι → IntervalList α → Bool)
    (T1 : Set (Q₁ × (Option (IntervalList α) × ι) × Q₁))
    (T2 : Set (Q₂ × IntervalList α × Q₂))
    (Q : Set Q₂) :
    NRes (Set ((Q₁ × Q₂) × IntervalList β × (Q₁ × Q₂)) × Set ((Q₁ × Q₂) × (Q₁ × Q₂))) :=
  NRes.foreach T1 (fun t acc ↦
    match t.2.1.1 with
    | none => subtransCompEpsInterval epsOut t.1 t.2.1.2 t.2.2 Q acc.1 acc.2
    | some l₁ => subtransCompInterval t.1 l₁ t.2.1.2 t.2.2 Fint feint T2 acc.1 acc.2) (∅, ∅)

/-- Interval-level algorithmic product computation `productTIntervalImp` combining the
`Refine_Monadic` `FOREACH` algorithm (Figures 7–10) with canonical interval algebra
(Section 4.1). -/
public noncomputable def productTIntervalImp {Q₁ Q₂ α ι β : Type*} [LinearOrder α]
    (T : IntervalSFT Q₁ α ι β) (A : IntervalSFA Q₂ α)
    (Fint : ι → IntervalList α → Option (IntervalList β))
    (feint : ι → IntervalList α → Bool) :
    NRes (IntervalESFA (Q₁ × Q₂) β) :=
  NRes.bind (prodsImp T.states A.states) (fun Q ↦
    NRes.bind (transCompIntervalImp T.epsOut Fint feint T.trans A.trans A.states) (fun D ↦
      NRes.bind (prodsImp T.init A.init) (fun I ↦
        NRes.bind (prodsImp T.accept A.accept) (fun Acc ↦
          NRes.ret ⟨Q, D.1, D.2, I, Acc⟩))))

private def intEpsD1 {Q₁ Q₂ ι β : Type*}
    (epsOut : ι → Option (IntervalList β)) (q : Q₁) (f : ι) (q' : Q₁) (Q : Set Q₂) :
    Set ((Q₁ × Q₂) × IntervalList β × (Q₁ × Q₂)) :=
  { t | ∃ p' l, p' ∈ Q ∧ epsOut f = some l ∧ t = ((q, p'), l, (q', p')) }

private def intEpsD2 {Q₁ Q₂ ι β : Type*}
    (epsOut : ι → Option (IntervalList β)) (q : Q₁) (f : ι) (q' : Q₁) (Q : Set Q₂) :
    Set ((Q₁ × Q₂) × (Q₁ × Q₂)) :=
  { e | ∃ p', p' ∈ Q ∧ epsOut f = none ∧ e = ((q, p'), (q', p')) }

private def intStdD1 {Q₁ Q₂ α ι β : Type*} [LinearOrder α]
    (q : Q₁) (l₁ : IntervalList α) (f : ι) (q' : Q₁)
    (Fint : ι → IntervalList α → Option (IntervalList β))
    (T2 : Set (Q₂ × IntervalList α × Q₂)) :
    Set ((Q₁ × Q₂) × IntervalList β × (Q₁ × Q₂)) :=
  { t | ∃ p' l₂ r' outL, (p', l₂, r') ∈ T2 ∧
      nemptyIs (intersectIs l₁ l₂) = true ∧
      Fint f (intersectIs l₁ l₂) = some outL ∧ t = ((q, p'), outL, (q', r')) }

private def intStdD2 {Q₁ Q₂ α ι : Type*} [LinearOrder α]
    (q : Q₁) (l₁ : IntervalList α) (f : ι) (q' : Q₁)
    (feint : ι → IntervalList α → Bool)
    (T2 : Set (Q₂ × IntervalList α × Q₂)) :
    Set ((Q₁ × Q₂) × (Q₁ × Q₂)) :=
  { e | ∃ p' l₂ r', (p', l₂, r') ∈ T2 ∧
      nemptyIs (intersectIs l₁ l₂) = true ∧
      feint f (intersectIs l₁ l₂) = true ∧ e = ((q, p'), (q', r')) }

private theorem subtransCompEpsInterval_eq_ret {Q₁ Q₂ ι β : Type*}
    (epsOut : ι → Option (IntervalList β)) (q : Q₁) (f : ι) (q' : Q₁) {Q : Set Q₂}
    (D1 : Set ((Q₁ × Q₂) × IntervalList β × (Q₁ × Q₂)))
    (D2 : Set ((Q₁ × Q₂) × (Q₁ × Q₂)))
    (hQ : Q.Finite) :
    subtransCompEpsInterval epsOut q f q' Q D1 D2 =
      NRes.ret (D1 ∪ intEpsD1 epsOut q f q' Q, D2 ∪ intEpsD2 epsOut q f q' Q) := by
  refine NRes.foreach_eq_ret_of_invariant
    (I := fun it acc ↦
      acc = (D1 ∪ intEpsD1 epsOut q f q' (Q \ it), D2 ∪ intEpsD2 epsOut q f q' (Q \ it)))
    hQ (by simp [intEpsD1, intEpsD2]) ?_ (by simp)
  intro it p' acc hsub hmem hacc
  have hsdiff := mem_sdiff_sdiff_singleton hsub hmem
  cases hM : epsOut f with
  | none =>
    refine ⟨(acc.1, insert ((q, p'), (q', p')) acc.2), rfl, ?_⟩
    rw [hacc]
    refine Prod.ext (by ext t; simp [intEpsD1, hM]) ?_
    ext e
    simp only [Set.mem_insert_iff, Set.mem_union, intEpsD2, Set.mem_ofPred_eq, hsdiff, hM,
      true_and]
    constructor
    · rintro (rfl | he | ⟨r, hr, rfl⟩)
      · exact Or.inr ⟨p', Or.inl rfl, rfl⟩
      · exact Or.inl he
      · exact Or.inr ⟨r, Or.inr hr, rfl⟩
    · rintro (he | ⟨r, rfl | hr, rfl⟩)
      · exact Or.inr (Or.inl he)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨r, hr, rfl⟩)
  | some l =>
    refine ⟨(insert ((q, p'), l, (q', p')) acc.1, acc.2), rfl, ?_⟩
    rw [hacc]
    refine Prod.ext ?_ (by ext e; simp [intEpsD2, hM])
    ext t
    simp only [Set.mem_insert_iff, Set.mem_union, intEpsD1, Set.mem_ofPred_eq, hsdiff, hM,
      Option.some.injEq]
    constructor
    · rintro (rfl | ht | ⟨r, l', hr, rfl, rfl⟩)
      · exact Or.inr ⟨p', l, Or.inl rfl, rfl, rfl⟩
      · exact Or.inl ht
      · exact Or.inr ⟨r, l, Or.inr hr, rfl, rfl⟩
    · rintro (ht | ⟨r, l', rfl | hr, rfl, rfl⟩)
      · exact Or.inr (Or.inl ht)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨r, l, hr, rfl, rfl⟩)

private theorem subtransCompInterval_eq_ret {Q₁ Q₂ α ι β : Type*} [LinearOrder α]
    (q : Q₁) (l₁ : IntervalList α) (f : ι) (q' : Q₁)
    (Fint : ι → IntervalList α → Option (IntervalList β))
    (feint : ι → IntervalList α → Bool)
    {T2 : Set (Q₂ × IntervalList α × Q₂)}
    (D1 : Set ((Q₁ × Q₂) × IntervalList β × (Q₁ × Q₂)))
    (D2 : Set ((Q₁ × Q₂) × (Q₁ × Q₂)))
    (hT2 : T2.Finite) :
    subtransCompInterval q l₁ f q' Fint feint T2 D1 D2 =
      NRes.ret (D1 ∪ intStdD1 q l₁ f q' Fint T2, D2 ∪ intStdD2 q l₁ f q' feint T2) := by
  refine NRes.foreach_eq_ret_of_invariant
    (I := fun it acc ↦
      acc = (D1 ∪ intStdD1 q l₁ f q' Fint (T2 \ it),
             D2 ∪ intStdD2 q l₁ f q' feint (T2 \ it)))
    hT2 (by simp [intStdD1, intStdD2]) ?_ (by simp)
  intro it t acc hsub hmem hacc
  rcases t with ⟨p', l₂, r'⟩
  have hsdiff := mem_sdiff_sdiff_singleton hsub hmem
  cases hne : nemptyIs (intersectIs l₁ l₂) with
  | false =>
    dsimp only
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine ⟨acc, rfl, ?_⟩
    rw [hacc]
    refine Prod.ext ?_ ?_
    · ext x
      simp only [Set.mem_union, intStdD1, Set.mem_ofPred_eq, hsdiff]
      constructor
      · rintro (hx | ⟨a, s, b, outL, hmem', hne', hF', rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨a, s, b, outL, Or.inr hmem', hne', hF', rfl⟩
      · rintro (hx | ⟨a, s, b, outL, hEq | hmem', hne', hF', rfl⟩)
        · exact Or.inl hx
        · cases hEq; rw [hne] at hne'; cases hne'
        · exact Or.inr ⟨a, s, b, outL, hmem', hne', hF', rfl⟩
    · ext e
      simp only [Set.mem_union, intStdD2, Set.mem_ofPred_eq, hsdiff]
      constructor
      · rintro (he | ⟨a, s, b, hmem', hne', hfe', rfl⟩)
        · exact Or.inl he
        · exact Or.inr ⟨a, s, b, Or.inr hmem', hne', hfe', rfl⟩
      · rintro (he | ⟨a, s, b, hEq | hmem', hne', hfe', rfl⟩)
        · exact Or.inl he
        · cases hEq; rw [hne] at hne'; cases hne'
        · exact Or.inr ⟨a, s, b, hmem', hne', hfe', rfl⟩
  | true =>
    dsimp only
    simp only [hne, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [hacc]
    refine Prod.ext ?_ ?_
    · ext x
      cases hF : Fint f (intersectIs l₁ l₂) with
      | none =>
        simp only [Set.mem_union, intStdD1, Set.mem_ofPred_eq, hsdiff]
        constructor
        · rintro (hx | ⟨a, s, b, outL, hmem', hne', hF', rfl⟩)
          · exact Or.inl hx
          · exact Or.inr ⟨a, s, b, outL, Or.inr hmem', hne', hF', rfl⟩
        · rintro (hx | ⟨a, s, b, outL, hEq | hmem', hne', hF', rfl⟩)
          · exact Or.inl hx
          · cases hEq; rw [hF] at hF'; cases hF'
          · exact Or.inr ⟨a, s, b, outL, hmem', hne', hF', rfl⟩
      | some outL₀ =>
        simp only [Set.mem_insert_iff, Set.mem_union, intStdD1, Set.mem_ofPred_eq, hsdiff]
        constructor
        · rintro (rfl | hx | ⟨a, s, b, outL, hmem', hne', hF', rfl⟩)
          · exact Or.inr ⟨p', l₂, r', outL₀, Or.inl rfl, hne, hF, rfl⟩
          · exact Or.inl hx
          · exact Or.inr ⟨a, s, b, outL, Or.inr hmem', hne', hF', rfl⟩
        · rintro (hx | ⟨a, s, b, outL, hEq | hmem', hne', hF', rfl⟩)
          · exact Or.inr (Or.inl hx)
          · cases hEq; rw [hF] at hF'; cases hF'; exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨a, s, b, outL, hmem', hne', hF', rfl⟩)
    · ext e
      cases hfe : feint f (intersectIs l₁ l₂) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_union, intStdD2, Set.mem_ofPred_eq,
          hsdiff]
        constructor
        · rintro (he | ⟨a, s, b, hmem', hne', hfe', rfl⟩)
          · exact Or.inl he
          · exact Or.inr ⟨a, s, b, Or.inr hmem', hne', hfe', rfl⟩
        · rintro (he | ⟨a, s, b, hEq | hmem', hne', hfe', rfl⟩)
          · exact Or.inl he
          · cases hEq; rw [hfe] at hfe'; cases hfe'
          · exact Or.inr ⟨a, s, b, hmem', hne', hfe', rfl⟩
      | true =>
        simp only [↓reduceIte, Set.mem_insert_iff, Set.mem_union, intStdD2, Set.mem_ofPred_eq,
          hsdiff]
        constructor
        · rintro (rfl | he | ⟨a, s, b, hmem', hne', hfe', rfl⟩)
          · exact Or.inr ⟨p', l₂, r', Or.inl rfl, hne, hfe, rfl⟩
          · exact Or.inl he
          · exact Or.inr ⟨a, s, b, Or.inr hmem', hne', hfe', rfl⟩
        · rintro (he | ⟨a, s, b, hEq | hmem', hne', hfe', rfl⟩)
          · exact Or.inr (Or.inl he)
          · cases hEq; exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨a, s, b, hmem', hne', hfe', rfl⟩)

private def intTransD1 {Q₁ Q₂ α ι β : Type*} [LinearOrder α]
    (epsOut : ι → Option (IntervalList β))
    (Fint : ι → IntervalList α → Option (IntervalList β))
    (T1 : Set (Q₁ × (Option (IntervalList α) × ι) × Q₁))
    (T2 : Set (Q₂ × IntervalList α × Q₂)) (Q : Set Q₂) :
    Set ((Q₁ × Q₂) × IntervalList β × (Q₁ × Q₂)) :=
  { t | ∃ p p' q f l, p' ∈ Q ∧ (p, (none, f), q) ∈ T1 ∧ epsOut f = some l ∧
      t = ((p, p'), l, (q, p')) } ∪
  { t | ∃ p p' q l₁ l₂ q' f outL,
      (p, (some l₁, f), q) ∈ T1 ∧ (p', l₂, q') ∈ T2 ∧
      nemptyIs (intersectIs l₁ l₂) = true ∧ Fint f (intersectIs l₁ l₂) = some outL ∧
      t = ((p, p'), outL, (q, q')) }

private def intTransD2 {Q₁ Q₂ α ι β : Type*} [LinearOrder α]
    (epsOut : ι → Option (IntervalList β))
    (feint : ι → IntervalList α → Bool)
    (T1 : Set (Q₁ × (Option (IntervalList α) × ι) × Q₁))
    (T2 : Set (Q₂ × IntervalList α × Q₂)) (Q : Set Q₂) :
    Set ((Q₁ × Q₂) × (Q₁ × Q₂)) :=
  { e | ∃ p p' q f, p' ∈ Q ∧ (p, (none, f), q) ∈ T1 ∧ epsOut f = none ∧
      e = ((p, p'), (q, p')) } ∪
  { e | ∃ p p' q l₁ l₂ q' f,
      (p, (some l₁, f), q) ∈ T1 ∧ (p', l₂, q') ∈ T2 ∧
      nemptyIs (intersectIs l₁ l₂) = true ∧ feint f (intersectIs l₁ l₂) = true ∧
      e = ((p, p'), (q, q')) }

private theorem transCompIntervalImp_eq_ret {Q₁ Q₂ α ι β : Type*} [LinearOrder α]
    (epsOut : ι → Option (IntervalList β))
    (Fint : ι → IntervalList α → Option (IntervalList β))
    (feint : ι → IntervalList α → Bool)
    {T1 : Set (Q₁ × (Option (IntervalList α) × ι) × Q₁)}
    {T2 : Set (Q₂ × IntervalList α × Q₂)} {Q : Set Q₂}
    (hT1 : T1.Finite) (hT2 : T2.Finite) (hQ : Q.Finite) :
    transCompIntervalImp epsOut Fint feint T1 T2 Q =
      NRes.ret (intTransD1 epsOut Fint T1 T2 Q, intTransD2 epsOut feint T1 T2 Q) := by
  refine NRes.foreach_eq_ret_of_invariant
    (I := fun it acc ↦
      acc = (intTransD1 epsOut Fint (T1 \ it) T2 Q, intTransD2 epsOut feint (T1 \ it) T2 Q))
    hT1 (by simp [intTransD1, intTransD2]) ?_ (by simp)
  intro it t acc hsub hmem hacc
  rcases t with ⟨q, ⟨g, f⟩, q'⟩
  have hsdiff := mem_sdiff_sdiff_singleton hsub hmem
  cases g with
  | none =>
    dsimp only
    rw [subtransCompEpsInterval_eq_ret epsOut q f q' acc.1 acc.2 hQ]
    refine ⟨_, rfl, ?_⟩
    rw [hacc]
    refine Prod.ext ?_ ?_
    · ext x
      simp only [Set.mem_union, intTransD1, intEpsD1, Set.mem_ofPred_eq, hsdiff]
      constructor
      · rintro ((⟨p, p', r, i, l, hp', ht, hM, rfl⟩ |
            ⟨p, p', r, l₁, l₂, r', i, outL, ht, ha, hne, hF, rfl⟩) |
            ⟨p', l, hp', hM, rfl⟩)
        · exact Or.inl ⟨p, p', r, i, l, hp', Or.inr ht, hM, rfl⟩
        · exact Or.inr ⟨p, p', r, l₁, l₂, r', i, outL, Or.inr ht, ha, hne, hF, rfl⟩
        · exact Or.inl ⟨q, p', q', f, l, hp', Or.inl rfl, hM, rfl⟩
      · rintro (⟨p, p', r, i, l, hp', hEq | ht, hM, rfl⟩ |
            ⟨p, p', r, l₁, l₂, r', i, outL, hEq | ht, ha, hne, hF, rfl⟩)
        · cases hEq; exact Or.inr ⟨p', l, hp', hM, rfl⟩
        · exact Or.inl (Or.inl ⟨p, p', r, i, l, hp', ht, hM, rfl⟩)
        · cases hEq
        · exact Or.inl (Or.inr ⟨p, p', r, l₁, l₂, r', i, outL, ht, ha, hne, hF, rfl⟩)
    · ext e
      simp only [Set.mem_union, intTransD2, intEpsD2, Set.mem_ofPred_eq, hsdiff]
      constructor
      · rintro ((⟨p, p', r, i, hp', ht, hM, rfl⟩ |
            ⟨p, p', r, l₁, l₂, r', i, ht, ha, hne, hfe, rfl⟩) |
            ⟨p', hp', hM, rfl⟩)
        · exact Or.inl ⟨p, p', r, i, hp', Or.inr ht, hM, rfl⟩
        · exact Or.inr ⟨p, p', r, l₁, l₂, r', i, Or.inr ht, ha, hne, hfe, rfl⟩
        · exact Or.inl ⟨q, p', q', f, hp', Or.inl rfl, hM, rfl⟩
      · rintro (⟨p, p', r, i, hp', hEq | ht, hM, rfl⟩ |
            ⟨p, p', r, l₁, l₂, r', i, hEq | ht, ha, hne, hfe, rfl⟩)
        · cases hEq; exact Or.inr ⟨p', hp', hM, rfl⟩
        · exact Or.inl (Or.inl ⟨p, p', r, i, hp', ht, hM, rfl⟩)
        · cases hEq
        · exact Or.inl (Or.inr ⟨p, p', r, l₁, l₂, r', i, ht, ha, hne, hfe, rfl⟩)
  | some l₁ =>
    dsimp only
    rw [subtransCompInterval_eq_ret q l₁ f q' Fint feint acc.1 acc.2 hT2]
    refine ⟨_, rfl, ?_⟩
    rw [hacc]
    refine Prod.ext ?_ ?_
    · ext x
      simp only [Set.mem_union, intTransD1, intStdD1, Set.mem_ofPred_eq, hsdiff]
      constructor
      · rintro ((⟨p, p', r, i, l, hp', ht, hM, rfl⟩ |
            ⟨p, p', r, s₁, s₂, r', i, outL, ht, ha, hne, hF, rfl⟩) |
            ⟨p', s₂, r', outL, ha, hne, hF, rfl⟩)
        · exact Or.inl ⟨p, p', r, i, l, hp', Or.inr ht, hM, rfl⟩
        · exact Or.inr ⟨p, p', r, s₁, s₂, r', i, outL, Or.inr ht, ha, hne, hF, rfl⟩
        · exact Or.inr ⟨q, p', q', l₁, s₂, r', f, outL, Or.inl rfl, ha, hne, hF, rfl⟩
      · rintro (⟨p, p', r, i, l, hp', hEq | ht, hM, rfl⟩ |
            ⟨p, p', r, s₁, s₂, r', i, outL, hEq | ht, ha, hne, hF, rfl⟩)
        · cases hEq
        · exact Or.inl (Or.inl ⟨p, p', r, i, l, hp', ht, hM, rfl⟩)
        · cases hEq; exact Or.inr ⟨p', s₂, r', outL, ha, hne, hF, rfl⟩
        · exact Or.inl (Or.inr ⟨p, p', r, s₁, s₂, r', i, outL, ht, ha, hne, hF, rfl⟩)
    · ext e
      simp only [Set.mem_union, intTransD2, intStdD2, Set.mem_ofPred_eq, hsdiff]
      constructor
      · rintro ((⟨p, p', r, i, hp', ht, hM, rfl⟩ |
            ⟨p, p', r, s₁, s₂, r', i, ht, ha, hne, hfe, rfl⟩) |
            ⟨p', s₂, r', ha, hne, hfe, rfl⟩)
        · exact Or.inl ⟨p, p', r, i, hp', Or.inr ht, hM, rfl⟩
        · exact Or.inr ⟨p, p', r, s₁, s₂, r', i, Or.inr ht, ha, hne, hfe, rfl⟩
        · exact Or.inr ⟨q, p', q', l₁, s₂, r', f, Or.inl rfl, ha, hne, hfe, rfl⟩
      · rintro (⟨p, p', r, i, hp', hEq | ht, hM, rfl⟩ |
            ⟨p, p', r, s₁, s₂, r', i, hEq | ht, ha, hne, hfe, rfl⟩)
        · cases hEq
        · exact Or.inl (Or.inl ⟨p, p', r, i, hp', ht, hM, rfl⟩)
        · cases hEq; exact Or.inr ⟨p', s₂, r', ha, hne, hfe, rfl⟩
        · exact Or.inl (Or.inr ⟨p, p', r, s₁, s₂, r', i, ht, ha, hne, hfe, rfl⟩)

/-- **Interval-level product refinement correctness** (Section 4.1 + Figures 7–11):
`productTIntervalImp` preserves canonical interval form on every output transition and refines
the abstract product `productT T.toSFT A.toSFA F` through `semIs`. -/
public theorem productTIntervalImp_correct {Q₁ Q₂ α ι β : Type*}
    [LinearOrder α] [LinearOrder β]
    (T : IntervalSFT Q₁ α ι β) (A : IntervalSFA Q₂ α)
    (F : Tlabel α β → Set α → Option (Set β))
    (Fint : ι → IntervalList α → Option (IntervalList β))
    (feint : ι → IntervalList α → Bool)
    (hTT : T.trans.Finite) (hTA : A.trans.Finite)
    (hQ : A.states.Finite) (hTQ : T.states.Finite)
    (hI : A.init.Finite) (hTI : T.init.Finite)
    (hF : A.accept.Finite) (hTF : T.accept.Finite)
    (hcanT : T.AllCanonical) (hcanA : A.AllCanonical)
    (heps : ∀ f, (T.epsOut f).map semIs = T.labelMap f none)
    (hFint : ∀ f l, Canonical l → (Fint f l).map semIs = F (T.labelMap f) (semIs l))
    (hFintCan : ∀ f l outL, Canonical l → Fint f l = some outL → Canonical outL)
    (hfeint : ∀ f l, Canonical l →
      (feint f l = true ↔ ∃ x ∈ semIs l, T.labelMap f (some x) = none)) :
    productTIntervalImp T A Fint feint ≤
      NRes.spec (fun E ↦ E.AllCanonical ∧ E.toESFA = productT T.toSFT A.toSFA F) := by
  have hret : productTIntervalImp T A Fint feint =
      NRes.ret ⟨T.states ×ˢ A.states,
        intTransD1 T.epsOut Fint T.trans A.trans A.states,
        intTransD2 T.epsOut feint T.trans A.trans A.states,
        T.init ×ˢ A.init, T.accept ×ˢ A.accept⟩ := by
    simp only [productTIntervalImp, prodsImp_eq_ret hTQ hQ, prodsImp_eq_ret hTI hI,
      prodsImp_eq_ret hTF hF,
      transCompIntervalImp_eq_ret T.epsOut Fint feint hTT hTA hQ, NRes.bind_ret]
  rw [hret, NRes.ret_le_spec_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, p'⟩ outL ⟨q, q'⟩ hmem
    rcases hmem with
      ⟨p₁, p₁', q₁, f, l, _, _, hepsOut, hEq⟩ |
      ⟨p₁, p₁', q₁, l₁, l₂, q₁', f, l, ht, ha, _, hFl, hEq⟩
    · injection hEq with _ h2
      injection h2 with hl _
      rw [hl]
      exact hcanT.2 f l hepsOut
    · injection hEq with _ h2
      injection h2 with hl _
      rw [hl]
      exact hFintCan f (intersectIs l₁ l₂) l
        (canonical_intersectIs (hcanT.1 _ _ _ _ ht) (hcanA _ _ _ ha)) hFl
  · refine eSFA.ext (by simp) ?_ ?_ (by simp) (by simp)
    · ext ⟨⟨p, p'⟩, S, ⟨q, q'⟩⟩
      simp only [IntervalESFA.toESFA_trans, productT_trans, IntervalSFT.toSFT_trans,
        IntervalSFT.toSFT_labelMap, IntervalSFA.toSFA_states, IntervalSFA.toSFA_trans,
        intTransD1, Set.mem_image, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨a, a'⟩, outL, ⟨b, b'⟩⟩,
          ⟨p₁, p₁', q₁, f, l, hp', ht, hEps, hEq⟩ |
          ⟨p₁, p₁', q₁, l₁, l₂, q₁', f, l, ht, ha, hne, hFl, hEq⟩, hImg⟩
        · cases hEq; cases hImg
          have hM : T.labelMap f none = some (semIs outL) := by
            rw [← heps f, hEps]; rfl
          exact Or.inl ⟨p, p', q, f, semIs outL, hp', ⟨_, ht, rfl⟩, hM, rfl⟩
        · cases hEq; cases hImg
          have hc1 : Canonical l₁ := hcanT.1 _ _ _ _ ht
          have hc2 : Canonical l₂ := hcanA _ _ _ ha
          have hcI : Canonical (intersectIs l₁ l₂) := canonical_intersectIs hc1 hc2
          have hsemI : semIs (intersectIs l₁ l₂) = semIs l₁ ∩ semIs l₂ :=
            semIs_intersectIs hc1 hc2
          have hneS : (semIs l₁ ∩ semIs l₂).Nonempty := by
            rw [← hsemI]; exact (nemptyIs_eq_true_iff _).mp hne
          have hFS : F (T.labelMap f) (semIs l₁ ∩ semIs l₂) = some (semIs outL) := by
            rw [← hsemI, ← hFint f _ hcI, hFl]; rfl
          exact Or.inr ⟨p, p', q, semIs l₁, semIs l₂, q', f, semIs outL,
            ⟨_, ht, rfl⟩, ⟨_, ha, rfl⟩, hneS, hFS, rfl⟩
      · rintro (⟨p₁, p₁', q₁, f, S₁, hp', ⟨⟨tp, ⟨tg, tf⟩, tq⟩, ht, hEqT⟩, hM, hEq⟩ |
          ⟨p₁, p₁', q₁, σ₁, σ₂, q₁', f, S₁,
            ⟨⟨tp, ⟨tg, tf⟩, tq⟩, ht, hEqT⟩, ⟨⟨ap, al, aq⟩, ha, hEqA⟩, hneS, hFS, hEq⟩)
        · cases hEq
          injection hEqT with htp hrest
          injection hrest with hgf htq
          injection hgf with hg hf
          dsimp only at htp hg hf htq
          subst htp; subst hf; subst htq
          cases tg with
          | some _ => cases hg
          | none =>
            have hMap : (T.epsOut tf).map semIs = some S := (heps tf).trans hM
            cases hEps : T.epsOut tf with
            | none => rw [hEps] at hMap; cases hMap
            | some l =>
              rw [hEps] at hMap
              injection hMap with hS
              exact ⟨((tp, p'), l, (tq, p')),
                Or.inl ⟨tp, p', tq, tf, l, hp', ht, hEps, rfl⟩, by simp [hS]⟩
        · cases hEq
          injection hEqT with htp hrest
          injection hrest with hgf htq
          injection hgf with hg hf
          injection hEqA with hap hrestA
          injection hrestA with hal haq
          dsimp only at htp hg hf htq hap hal haq
          subst htp; subst hf; subst htq; subst hap; subst hal; subst haq
          cases tg with
          | none => cases hg
          | some l₁ =>
            injection hg with hσ₁
            subst hσ₁
            have hc1 : Canonical l₁ := hcanT.1 _ _ _ _ ht
            have hc2 : Canonical al := hcanA _ _ _ ha
            have hcI : Canonical (intersectIs l₁ al) := canonical_intersectIs hc1 hc2
            have hsemI : semIs (intersectIs l₁ al) = semIs l₁ ∩ semIs al :=
              semIs_intersectIs hc1 hc2
            have hneI : nemptyIs (intersectIs l₁ al) = true :=
              (nemptyIs_eq_true_iff _).mpr (hsemI.symm ▸ hneS)
            have hMap : (Fint tf (intersectIs l₁ al)).map semIs = some S := by
              rw [hFint tf _ hcI, hsemI]
              exact hFS
            cases hFl : Fint tf (intersectIs l₁ al) with
            | none => rw [hFl] at hMap; cases hMap
            | some outL =>
              rw [hFl] at hMap
              injection hMap with hS
              exact ⟨((tp, ap), outL, (tq, aq)),
                Or.inr ⟨tp, ap, tq, l₁, al, aq, tf, outL, ht, ha, hneI, hFl, rfl⟩, by simp [hS]⟩
    · ext ⟨⟨p, p'⟩, ⟨q, q'⟩⟩
      simp only [IntervalESFA.toESFA_epsTrans, productT_epsTrans, IntervalSFT.toSFT_trans,
        IntervalSFT.toSFT_labelMap, IntervalSFA.toSFA_states, IntervalSFA.toSFA_trans,
        intTransD2, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro (⟨p₁, p₁', q₁, f, hp', ht, hEps, hEq⟩ |
          ⟨p₁, p₁', q₁, l₁, l₂, q₁', f, ht, ha, hne, hfe, hEq⟩)
        · cases hEq
          have hM : T.labelMap f none = none := by rw [← heps f, hEps]; rfl
          exact Or.inl ⟨p, p', q, f, hp', ⟨_, ht, rfl⟩, hM, rfl⟩
        · cases hEq
          have hc1 : Canonical l₁ := hcanT.1 _ _ _ _ ht
          have hc2 : Canonical l₂ := hcanA _ _ _ ha
          have hcI : Canonical (intersectIs l₁ l₂) := canonical_intersectIs hc1 hc2
          have hsemI : semIs (intersectIs l₁ l₂) = semIs l₁ ∩ semIs l₂ :=
            semIs_intersectIs hc1 hc2
          have hneS : (semIs l₁ ∩ semIs l₂).Nonempty := by
            rw [← hsemI]; exact (nemptyIs_eq_true_iff _).mp hne
          have hex : ∃ x ∈ semIs l₁ ∩ semIs l₂, T.labelMap f (some x) = none := by
            rw [← hsemI]; exact (hfeint f _ hcI).mp hfe
          exact Or.inr ⟨p, p', q, semIs l₁, semIs l₂, q', f,
            ⟨_, ht, rfl⟩, ⟨_, ha, rfl⟩, hneS, hex, rfl⟩
      · rintro (⟨p₁, p₁', q₁, f, hp', ⟨⟨tp, ⟨tg, tf⟩, tq⟩, ht, hEqT⟩, hM, hEq⟩ |
          ⟨p₁, p₁', q₁, σ₁, σ₂, q₁', f,
            ⟨⟨tp, ⟨tg, tf⟩, tq⟩, ht, hEqT⟩, ⟨⟨ap, al, aq⟩, ha, hEqA⟩, hneS, hex, hEq⟩)
        · cases hEq
          injection hEqT with htp hrest
          injection hrest with hgf htq
          injection hgf with hg hf
          dsimp only at htp hg hf htq
          subst htp; subst hf; subst htq
          cases tg with
          | some _ => cases hg
          | none =>
            have hMap : (T.epsOut tf).map semIs = none := (heps tf).trans hM
            cases hEps : T.epsOut tf with
            | some _ => rw [hEps] at hMap; cases hMap
            | none => exact Or.inl ⟨tp, p', tq, tf, hp', ht, hEps, rfl⟩
        · cases hEq
          injection hEqT with htp hrest
          injection hrest with hgf htq
          injection hgf with hg hf
          injection hEqA with hap hrestA
          injection hrestA with hal haq
          dsimp only at htp hg hf htq hap hal haq
          subst htp; subst hf; subst htq; subst hap; subst hal; subst haq
          cases tg with
          | none => cases hg
          | some l₁ =>
            injection hg with hσ₁
            subst hσ₁
            have hc1 : Canonical l₁ := hcanT.1 _ _ _ _ ht
            have hc2 : Canonical al := hcanA _ _ _ ha
            have hcI : Canonical (intersectIs l₁ al) := canonical_intersectIs hc1 hc2
            have hsemI : semIs (intersectIs l₁ al) = semIs l₁ ∩ semIs al :=
              semIs_intersectIs hc1 hc2
            have hneI : nemptyIs (intersectIs l₁ al) = true :=
              (nemptyIs_eq_true_iff _).mpr (hsemI.symm ▸ hneS)
            have hfe : feint tf (intersectIs l₁ al) = true :=
              (hfeint tf _ hcI).mpr (hsemI.symm ▸ hex)
            exact Or.inr ⟨tp, ap, tq, l₁, al, aq, tf, ht, ha, hneI, hfe, rfl⟩

end Papers.arxiv_2504_07203
