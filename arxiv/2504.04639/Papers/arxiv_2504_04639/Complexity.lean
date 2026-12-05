module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.Closures
public import Papers.arxiv_2504_04639.LogSpaceList
public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Promise Search Problems, `TFNP`/`TFNP₁` Hardness, Rounding PCSPs, and Megiddo–Papadimitriou

This module formalizes the complexity-theoretic definitions and structural theorems of Larrauri
(`arXiv:2504.04639`, Sections 2, 7, and 9):

- Promise search problems (`PromiseSearchProblem`), polynomial-time solvers
  (`SolvesPromiseSearch`), polynomial-time and log-space many-one search reductions
  (`PolyPromiseSearchRed`, `LogSpacePromiseSearchRed`, `LogSpacePromiseSearchEquiv`), and
  hardness for `TFNP` and `TFNP₁` (`TFNP1`, `TFNPHardFamily`, `TFNP1HardFamily`).
- Search PCSPs (`sPCSP`), relaxation rounding problems (`sPCSPRelax`), and
  **Fact `fact:rounding_to_pcsp`** (`sPCSPRelax_eq_sPCSP_freeStruct`).
- Generalized many-one reductions (`ValidSearchAnswer`, `GenManyOneRed`),
  **Megiddo–Papadimitriou (1991, Theorem 2.1)** (`NP_eq_coNP_of_genManyOneHard_TFNP`), and the
  **Section 7 Discussion Theorem** (`not_fnpHard_sPCSP_of_polyDecision`, `main.tex:3143-3148`):
  if `PCSP(A, B)` is decidable in polynomial time and `NP ≠ coNP`, then `sPCSP(A, B)` is not
  `FNP`-hard under generalized many-one reductions (hence `FNP`-intermediate if not in `FP`).
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Promise Search Problems and Many-One Search Reductions (`main.tex:290-305`) -/

/-- A promise search problem on instances of type `α`: a promise predicate `Promise` on instances
and a relation `Sol` assigning valid bitstring certificates to instances. -/
@[ext] structure PromiseSearchProblem (α : Type) where
  /-- The promise subset of valid instances. -/
  Promise : α → Prop
  /-- The relation specifying valid bitstring solutions. -/
  Sol : α → List Bool → Prop

/-- A function `f : α → List Bool` solves a promise search problem `P` if it outputs a valid
solution on every promised instance. -/
@[expose] def SolvesPromiseSearch {α : Type} (P : PromiseSearchProblem α)
    (f : α → List Bool) : Prop :=
  ∀ a, P.Promise a → P.Sol a (f a)

/-- `P` is solvable in polynomial time if some polynomial-time function solves `P` on all promised
instances. -/
@[expose] def PromiseSearchInFP {α : Type} (enc : α ↪ List Bool)
    (P : PromiseSearchProblem α) : Prop :=
  ∃ f : α → List Bool, ComputableInPolyTime f enc encBits ∧ SolvesPromiseSearch P f

/-- A polynomial-time many-one reduction from a promise search problem `P` to a promise search
problem `Q` (`main.tex:295`, `898-904`): polynomial-time maps `α` and `β` preserving the promise
forward and pulling back solutions on promised instances. -/
@[expose] def PolyPromiseSearchRed {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (P : PromiseSearchProblem α) (Q : PromiseSearchProblem β) : Prop :=
  ∃ (f : α → β) (g : α × List Bool → List Bool),
    ComputableInPolyTime f encA encB ∧
    ComputableInPolyTime g (encPair encA encBits) encBits ∧
    (∀ a, P.Promise a → Q.Promise (f a)) ∧
    (∀ a w, P.Promise a → Q.Sol (f a) w → P.Sol a (g (a, w)))

/-- A log-space many-one reduction from a promise search problem `P` to a promise search problem `Q`
(`main.tex:1145-1146`). -/
@[expose] def LogSpacePromiseSearchRed {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (P : PromiseSearchProblem α) (Q : PromiseSearchProblem β) : Prop :=
  ∃ (f : α → β) (g : α × List Bool → List Bool),
    ComputableInLogSpace f encA encB ∧
    ComputableInLogSpace g (encPair encA encBits) encBits ∧
    (∀ a, P.Promise a → Q.Promise (f a)) ∧
    (∀ a w, P.Promise a → Q.Sol (f a) w → P.Sol a (g (a, w)))

/-- Log-space equivalence of two promise search problems. -/
@[expose] def LogSpacePromiseSearchEquiv {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (P : PromiseSearchProblem α) (Q : PromiseSearchProblem β) : Prop :=
  LogSpacePromiseSearchRed encA encB P Q ∧ LogSpacePromiseSearchRed encB encA Q P

/-- Every log-space promise search reduction is a polynomial-time promise search reduction. -/
theorem LogSpacePromiseSearchRed.toPoly {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {P : PromiseSearchProblem α} {Q : PromiseSearchProblem β}
    (h : LogSpacePromiseSearchRed encA encB P Q) :
    PolyPromiseSearchRed encA encB P Q :=
  let ⟨f, g, hf, hg, hprom, hsol⟩ := h
  ⟨f, g, hf.computableInPolyTime, hg.computableInPolyTime, hprom, hsol⟩

/-- Reflexivity of polynomial-time promise search reducibility. -/
theorem PolyPromiseSearchRed.refl {α : Type} (encA : α ↪ List Bool)
    (P : PromiseSearchProblem α) : PolyPromiseSearchRed encA encA P P :=
  ⟨id, Prod.snd, .id', .snd encA encBits, fun _ h => h, fun _ _ _ h => h⟩

/-- Transitivity of polynomial-time promise search reducibility. -/
theorem PolyPromiseSearchRed.trans {α β γ : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {P : PromiseSearchProblem α} {Q : PromiseSearchProblem β} {R : PromiseSearchProblem γ}
    (hPQ : PolyPromiseSearchRed encA encB P Q) (hQR : PolyPromiseSearchRed encB encC Q R) :
    PolyPromiseSearchRed encA encC P R := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hp₁, hs₁⟩ := hPQ
  obtain ⟨f₂, g₂, hf₂, hg₂, hp₂, hs₂⟩ := hQR
  refine ⟨f₂ ∘ f₁, fun x => g₁ (x.1, g₂ (f₁ x.1, x.2)), hf₂.comp hf₁, ?_,
    fun a ha => hp₂ _ (hp₁ a ha), fun a w ha hw => hs₁ a _ ha (hs₂ (f₁ a) w (hp₁ a ha) hw)⟩
  fun_prop

/-- Reflexivity of log-space promise search reducibility. -/
theorem LogSpacePromiseSearchRed.refl {α : Type} (encA : α ↪ List Bool)
    (P : PromiseSearchProblem α) : LogSpacePromiseSearchRed encA encA P P :=
  ⟨id, Prod.snd, .id, .snd encA encBits, fun _ h => h, fun _ _ _ h => h⟩

/-- Transitivity of log-space promise search reducibility. -/
theorem LogSpacePromiseSearchRed.trans {α β γ : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {P : PromiseSearchProblem α} {Q : PromiseSearchProblem β} {R : PromiseSearchProblem γ}
    (hPQ : LogSpacePromiseSearchRed encA encB P Q) (hQR : LogSpacePromiseSearchRed encB encC Q R) :
    LogSpacePromiseSearchRed encA encC P R := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hp₁, hs₁⟩ := hPQ
  obtain ⟨f₂, g₂, hf₂, hg₂, hp₂, hs₂⟩ := hQR
  refine ⟨f₂ ∘ f₁, fun x => g₁ (x.1, g₂ (f₁ x.1, x.2)), hf₂.comp hf₁, ?_,
    fun a ha => hp₂ _ (hp₁ a ha), fun a w ha hw => hs₁ a _ ha (hs₂ (f₁ a) w (hp₁ a ha) hw)⟩
  have hfst : ComputableInLogSpace (fun x : α × List Bool => x.1)
      (encPair encA encBits) encA := .fst encA encBits
  have hsnd : ComputableInLogSpace (fun x : α × List Bool => x.2)
      (encPair encA encBits) encBits := .snd encA encBits
  have hinner : ComputableInLogSpace (fun x : α × List Bool => g₂ (f₁ x.1, x.2))
      (encPair encA encBits) encBits :=
    hg₂.comp ((hf₁.comp hfst).pair hsnd)
  exact hg₁.comp (hfst.pair hinner)

/-- Polynomial-time solvability pulls back along polynomial-time promise search reductions. -/
theorem PolyPromiseSearchRed.inFP {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {P : PromiseSearchProblem α} {Q : PromiseSearchProblem β}
    (hPQ : PolyPromiseSearchRed encA encB P Q) (hQ : PromiseSearchInFP encB Q) :
    PromiseSearchInFP encA P := by
  obtain ⟨f, g, hf, hg, hp, hs⟩ := hPQ
  obtain ⟨s, hsComp, hsolve⟩ := hQ
  refine ⟨fun a => g (a, s (f a)), ?_, fun a ha => hs a _ ha (hsolve (f a) (hp a ha))⟩
  fun_prop

/-- View an ordinary (total) search relation `R : α → List Bool → Prop` as a promise search
problem with trivial promise `True`. -/
@[expose] def totalPromiseSearch {α : Type} (R : α → List Bool → Prop) :
    PromiseSearchProblem α where
  Promise _ := True
  Sol := R

/-- A total search problem `R ∈ TFNP encA` reduces to a promise search problem `Q` iff
`totalPromiseSearch R` reduces to `Q`. -/
theorem polyPromiseSearchRed_total_iff {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {R : α → List Bool → Prop} {Q : PromiseSearchProblem β} :
    PolyPromiseSearchRed encA encB (totalPromiseSearch R) Q ↔
      ∃ (f : α → β) (g : α × List Bool → List Bool),
        ComputableInPolyTime f encA encB ∧
        ComputableInPolyTime g (encPair encA encBits) encBits ∧
        (∀ a, Q.Promise (f a)) ∧ (∀ a w, Q.Sol (f a) w → R a (g (a, w))) := by
  simp [PolyPromiseSearchRed, totalPromiseSearch]

/-- **Unary `TFNP` (`TFNP₁`)** (`main.tex:300`): the class of total `FNP` search problems whose
inputs are natural numbers encoded in unary (`encUnary`). -/
@[expose] def TFNP1 : Set (ℕ → List Bool → Prop) :=
  TFNP encUnary

/-- A family of promise search problems `{Q_i}` is **`TFNP`-hard** (`main.tex:301`) if every
total search problem `R ∈ TFNP encBits` (over `{0, 1}^*`) has a polynomial-time many-one reduction
to some problem in the family. -/
@[expose] def TFNPHardFamily {ι : Type*} (α : ι → Type) (enc : ∀ i, α i ↪ List Bool)
    (Q : ∀ i, PromiseSearchProblem (α i)) : Prop :=
  ∀ (R : List Bool → List Bool → Prop), R ∈ TFNP encBits →
    ∃ i : ι, PolyPromiseSearchRed encBits (enc i) (totalPromiseSearch R) (Q i)

/-- A family of promise search problems `{Q_i}` is **`TFNP₁`-hard** (`main.tex:301`) if every
problem `R ∈ TFNP₁` has a polynomial-time many-one reduction to some problem in the family. -/
@[expose] def TFNP1HardFamily {ι : Type*} (α : ι → Type) (enc : ∀ i, α i ↪ List Bool)
    (Q : ∀ i, PromiseSearchProblem (α i)) : Prop :=
  ∀ R : ℕ → List Bool → Prop, R ∈ TFNP1 →
    ∃ i : ι, PolyPromiseSearchRed encUnary (enc i) (totalPromiseSearch R) (Q i)

/-- If every problem in a `TFNP`-hard family is in `FP`, then `TFNP ⊆ FP`. -/
theorem TFNPHardFamily.subset_FPSearch {ι : Type*} {α : ι → Type} {enc : ∀ i, α i ↪ List Bool}
    {Q : ∀ i, PromiseSearchProblem (α i)} (hHard : TFNPHardFamily α enc Q)
    (hFP : ∀ i, PromiseSearchInFP (enc i) (Q i)) :
    TFNP encBits ⊆ FPSearch encBits := by
  intro R hR
  obtain ⟨i, hred⟩ := hHard R hR
  obtain ⟨f, hf, hsolve⟩ := hred.inFP (hFP i)
  exact mem_FPSearch_of_total hR.1 hf fun a => hsolve a trivial

/-- If every problem in a `TFNP₁`-hard family is in `FP`, then `TFNP₁ ⊆ FP`. -/
theorem TFNP1HardFamily.subset_FPSearch {ι : Type*} {α : ι → Type} {enc : ∀ i, α i ↪ List Bool}
    {Q : ∀ i, PromiseSearchProblem (α i)} (hHard : TFNP1HardFamily α enc Q)
    (hFP : ∀ i, PromiseSearchInFP (enc i) (Q i)) :
    TFNP1 ⊆ FPSearch encUnary := by
  intro R hR
  obtain ⟨i, hred⟩ := hHard R hR
  obtain ⟨f, hf, hsolve⟩ := hred.inFP (hFP i)
  exact mem_FPSearch_of_total hR.1 hf fun a => hsolve a trivial

/-! ### Homomorphism Encodings, `sPCSP`, and Fact `fact:rounding_to_pcsp` -/

/-- Canonical bitstring encoding of a homomorphism `H : I → B` between finite relational
structures, storing the list of vertex images `H(0), …, H(|I| - 1)` in binary (`encList encNat`).
-/
@[expose] def encRelHom {sig : RelSig} {I : FinRelStruct sig} (B : FinRelStruct sig)
    (H : RelHom I.toRelStruct B.toRelStruct) : List Bool :=
  encList encNat ((List.finRange I.size).map fun v : Fin I.size => (H.toFun v : Fin B.size).val)

theorem encRelHom_eq_encList {sig : RelSig} {I : FinRelStruct sig} (B : FinRelStruct sig)
    (H : RelHom I.toRelStruct B.toRelStruct) :
    encRelHom B H =
      encList encNat
        ((List.finRange I.size).map fun v : Fin I.size => (H.toFun v : Fin B.size).val) := rfl

theorem frames_encRelHom {sig : RelSig} {I : FinRelStruct sig} (B : FinRelStruct sig)
    (H : RelHom I.toRelStruct B.toRelStruct) :
    frames (encRelHom B H) =
      (List.finRange I.size).map fun v : Fin I.size => encNat (H.toFun v : Fin B.size).val := by
  rw [encRelHom, frames_encList, List.map_map]; rfl

/-- Two homomorphisms `I → B` with the same bitstring encoding are equal. -/
theorem encRelHom_injective {sig : RelSig} {I : FinRelStruct sig} (B : FinRelStruct sig) :
    Function.Injective (encRelHom (I := I) B) := by
  intro H₁ H₂ h
  have hlist := (encList encNat).injective h
  apply RelHom.ext
  funext (v : Fin I.size)
  apply Fin.ext
  have hv := (List.ext_getElem_iff.mp hlist).2 v.val
    (by simp only [List.length_map, List.length_finRange]; exact v.isLt)
    (by simp only [List.length_map, List.length_finRange]; exact v.isLt)
  simpa only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta] using hv

/-- The search promise constraint satisfaction problem `sPCSP(G, B)` (`main.tex:373-376`, `1132`):
given a finite structure `I` promised to satisfy `I → G`, output the encoding of a homomorphism
`H : I → B`. -/
@[expose] def sPCSP {sig : RelSig} (G : RelStruct sig) (B : FinRelStruct sig) :
    PromiseSearchProblem (FinRelStruct sig) where
  Promise I := HasHom I.toRelStruct G
  Sol I w := ∃ H : RelHom I.toRelStruct B.toRelStruct, w = encRelHom B H

/-- The rounding problem `sPCSP_Q(A, B)` for a relaxation `Q ∈ {AIP, BLP, BLP+AIP}`
(`main.tex:413-417`): given a finite structure `I` accepted by `Q` on `A`, output a homomorphism
`H : I → B`. -/
@[expose] def sPCSPRelax {sig : RelSig} (Q : RelaxAlg) (A B : FinRelStruct sig) :
    PromiseSearchProblem (FinRelStruct sig) where
  Promise I := AlgAccepts Q A I
  Sol I w := ∃ H : RelHom I.toRelStruct B.toRelStruct, w = encRelHom B H

/-- **Fact `fact:rounding_to_pcsp`** (`main.tex:1128-1133`): For `Q ∈ {AIP, BLP, BLP+AIP}` and
every finite template `(A, B)`, the rounding problem `sPCSP_Q(A, B)` is identical to
`sPCSP(F_{M_Q}(A), B)`. -/
theorem sPCSPRelax_eq_sPCSP_freeStruct {sig : RelSig} (Q : RelaxAlg) (A B : FinRelStruct sig) :
    sPCSPRelax Q A B = sPCSP (freeStruct (relaxMinion Q) A) B := by
  ext I w
  · exact algAccepts_iff_hasHom_freeStruct Q A I
  · rfl

/-! ### Generalized Many-One Reductions and Megiddo–Papadimitriou (1991, Theorem 2.1) -/

/-- Valid answers (either `some w` for a solution or `none` for rejection) to a search problem
with promise / rejection semantics: given a rejection predicate `MayReject` and a solution
relation `Sol`, `some w` is valid iff `Sol a w`, and `none` is valid iff `MayReject a`. -/
@[expose] def ValidSearchAnswer {α : Type} (MayReject : α → Prop)
    (Sol : α → List Bool → Prop) (a : α) : Option (List Bool) → Prop
  | some w => Sol a w
  | none => MayReject a

/-- Standard answer validity for an ordinary (non-promise) search problem
`R : α → List Bool → Prop`: `some w` is valid iff `R a w`, and `none` is valid iff `a` has no
solution (`a ∉ searchDomain R`). -/
abbrev ValidStdAnswer {α : Type} (R : α → List Bool → Prop) :
    α → Option (List Bool) → Prop :=
  ValidSearchAnswer (fun a => a ∉ searchDomain R) R

/-- Answer validity for a promise search problem `P` with rejection semantics
(`main.tex:3146-3148`): `some w` is valid iff `P.Sol a w`, and `none` is valid iff
`¬ P.Promise a`. Thus on promised instances `none` is disallowed and any valid answer is a genuine
solution, while off-promise instances may either return a genuine solution or reject. -/
abbrev ValidPromiseAnswer {α : Type} (P : PromiseSearchProblem α) :
    α → Option (List Bool) → Prop :=
  ValidSearchAnswer (fun a => ¬ P.Promise a) P.Sol

/-- A **generalized many-one reduction** (Megiddo–Papadimitriou 1991, p. 319; `main.tex:3147`)
between two search-with-rejection problems specified by answer validity predicates `ValidA` and
`ValidB`: polynomial-time functions `f : α → β` and
`g : α × Option (List Bool) → Option (List Bool)` such that every valid answer to `f a` maps back
via `g` to a valid answer to `a`. -/
@[expose] def GenManyOneRed {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (ValidA : α → Option (List Bool) → Prop) (ValidB : β → Option (List Bool) → Prop) : Prop :=
  ∃ (f : α → β) (g : α × Option (List Bool) → Option (List Bool)),
    ComputableInPolyTime f encA encB ∧
    ComputableInPolyTime g (encPair encA (encOption encBits)) (encOption encBits) ∧
    ∀ a ans, ValidB (f a) ans → ValidA a (g (a, ans))

/-- Transitivity of generalized many-one reductions. -/
theorem GenManyOneRed.trans {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {VA : α → Option (List Bool) → Prop}
    {VB : β → Option (List Bool) → Prop} {VC : γ → Option (List Bool) → Prop}
    (hAB : GenManyOneRed encA encB VA VB) (hBC : GenManyOneRed encB encC VB VC) :
    GenManyOneRed encA encC VA VC := by
  obtain ⟨f₁, g₁, hf₁, hg₁, h₁⟩ := hAB
  obtain ⟨f₂, g₂, hf₂, hg₂, h₂⟩ := hBC
  refine ⟨f₂ ∘ f₁, fun x => g₁ (x.1, g₂ (f₁ x.1, x.2)), hf₂.comp hf₁, ?_,
    fun a ans h => h₁ a _ (h₂ (f₁ a) ans h)⟩
  fun_prop

/-- `FNP`-hardness of a search-with-rejection problem under generalized many-one reductions. -/
@[expose] def FNPHardGenManyOne {β : Type} (encB : β ↪ List Bool)
    (ValidB : β → Option (List Bool) → Prop) : Prop :=
  ∀ {α : Type} (encA : α ↪ List Bool) (R : α → List Bool → Prop), R ∈ FNP encA →
    GenManyOneRed encA encB (ValidStdAnswer R) ValidB

private theorem length_poly_bound {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encA encB) :
    ∃ q : Polynomial ℕ, ∀ a, (encB (f a)).length ≤ q.eval (encA a).length := by
  obtain ⟨d, e, hdeg⟩ := hf.exists_degree
  obtain ⟨c, hc⟩ := hdeg.2
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ e, fun a => ?_⟩
  simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C] using hc a

private theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)

/-- **Megiddo–Papadimitriou (1991, Theorem 2.1)** (`main.tex:3147`):
If an ordinary search problem `R` reduces via a generalized many-one reduction to a total search
problem `S ∈ TFNP encB`, then `searchDomain R ∈ coNP encA`. -/
theorem searchDomain_mem_coNP_of_genManyOneRed_TFNP {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {R : α → List Bool → Prop} {S : β → List Bool → Prop}
    (hS : S ∈ TFNP encB) (hred : GenManyOneRed encA encB (ValidStdAnswer R) (ValidStdAnswer S)) :
    searchDomain R ∈ coNP encA := by
  obtain ⟨⟨⟨p, hp⟩, V, hV, hSV⟩, htot⟩ := hS
  obtain ⟨f, g, hf, hg, hvalid⟩ := hred
  obtain ⟨q, hq⟩ := length_poly_bound hf
  let R' : α → List Bool → Prop := fun a w =>
    w.length ≤ (p.comp q).eval (encA a).length ∧
      (V (f a, w) && !(g (a, some w)).isSome) = true
  have hR'_FNP : R' ∈ FNP encA :=
    mem_FNP_iff_exists_bounded.mpr
      ⟨p.comp q, fun x => V (f x.1, x.2) && !(g (x.1, some x.2)).isSome, by fun_prop,
        fun _ _ => Iff.rfl⟩
  have hdom : searchDomain R' = (searchDomain R)ᶜ := by
    ext a
    constructor
    · rintro ⟨w, -, hcheck⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hcheck
      have hw : S (f a) w := (hSV (f a) w).mpr hcheck.1
      have hres := hvalid a (some w) hw
      rw [hcheck.2] at hres
      exact hres
    · intro hna
      obtain ⟨w, hw⟩ := htot (f a)
      refine ⟨w, ?_, ?_⟩
      · have hlen := hp (f a) w hw
        have hmono : p.eval (encB (f a)).length ≤ p.eval (q.eval (encA a).length) :=
          poly_eval_mono p (hq a)
        rw [Polynomial.eval_comp]
        exact hlen.trans hmono
      · simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none]
        refine ⟨(hSV (f a) w).mp hw, ?_⟩
        cases hg_eq : g (a, some w) with
        | none => rfl
        | some u =>
          have hru : R a u := by
            have := hvalid a (some w) hw
            rw [hg_eq] at this
            exact this
          exact (hna ⟨u, hru⟩).elim
  change (searchDomain R)ᶜ ∈ NP encA
  exact mem_NP_iff_exists_FNP.mpr ⟨R', hR'_FNP, hdom⟩

/-- **Megiddo–Papadimitriou (1991, Theorem 2.1)** (`main.tex:3147`):
If some problem `S ∈ TFNP encB` is `FNP`-hard under generalized many-one reductions, then
`NP encA = coNP encA` for every encoded type `(α, encA)`. -/
theorem NP_eq_coNP_of_genManyOneHard_TFNP {β : Type} {encB : β ↪ List Bool}
    {S : β → List Bool → Prop} (hS : S ∈ TFNP encB)
    (hHard : FNPHardGenManyOne encB (ValidStdAnswer S))
    {α : Type} (encA : α ↪ List Bool) : NP encA = coNP encA := by
  have hsub : NP encA ⊆ coNP encA := by
    intro A hA
    obtain ⟨R, hR, rfl⟩ := mem_NP_iff_exists_FNP.mp hA
    exact searchDomain_mem_coNP_of_genManyOneRed_TFNP hS (hHard encA R hR)
  refine Set.Subset.antisymm hsub fun A hA => ?_
  have hc : Aᶜ ∈ coNP encA := hsub hA
  simpa [coNP] using hc

/-! ### Section 7 Discussion Theorem: Search PCSPs Cannot Be `FNP`-Hard When Decision Is in `P` -/

/-- A Boolean function `Q : FinRelStruct sig → Bool` decides the promise constraint satisfaction
problem `PCSP(A, B)` if it accepts every instance `I → A` and rejects every instance `I ↛ B`. -/
@[expose] def DecidesPCSP {sig : RelSig} (A B : FinRelStruct sig)
    (Q : FinRelStruct sig → Bool) : Prop :=
  (∀ I : FinRelStruct sig, HasHom I.toRelStruct A.toRelStruct → Q I = true) ∧
  (∀ I : FinRelStruct sig, Q I = true → HasHom I.toRelStruct B.toRelStruct)

/-- The totalized rounding search problem associated with a decision algorithm `Q` solving
`PCSP(A, B)` (`main.tex:3135, 3147`): `true :: w` is a solution iff `w` encodes a homomorphism
`I → B`, and `[false]` is a solution iff `Q I = false`. -/
@[expose] def totalRoundingSearch {sig : RelSig} (Q : FinRelStruct sig → Bool)
    (B : FinRelStruct sig) (I : FinRelStruct sig) : List Bool → Prop
  | true :: w => ∃ H : RelHom I.toRelStruct B.toRelStruct, w = encRelHom B H
  | [false] => Q I = false
  | _ => False

private def checkRelHomRaw {sig : RelSig} (B : FinRelStruct sig)
    (I : FinRelStruct sig) (vals : List ℕ) : Bool :=
  decide (vals.length = I.size) &&
  vals.all (fun y => decide (y < B.size)) &&
  (List.finRange (FinEnum.card sig.Sym)).all fun idx =>
    let relB := (finRelStructToRaw B).2.getD idx.val []
    ((finRelStructToRaw I).2.getD idx.val []).all fun tup =>
      (tup.map fun v => vals.getD v 0) ∈ relB

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem finRelStructToRaw_snd_getD {sig : RelSig} (I : FinRelStruct sig)
    (idx : Fin (FinEnum.card sig.Sym)) :
    (finRelStructToRaw I).2.getD idx.val [] =
      let R := (FinEnum.equiv (α := sig.Sym)).symm idx
      (I.rels R).map fun t => (List.finRange (sig.ar R)).map fun i => (t i).val := by
  have hlen : idx.val < (finRelStructToRaw I).2.length := by rw [finRelStructToRaw_snd]; simp
  rw [list_getD_eq_getElem _ _ _ hlen]
  simp only [finRelStructToRaw_snd, List.getElem_map]
  have hfg : (List.finRange (FinEnum.card sig.Sym))[idx.val]'(by simp) = idx := by
    simp [List.getElem_finRange]
  generalize_proofs hpf
  have hfg' : (List.finRange (FinEnum.card sig.Sym))[idx.val]'hpf = idx := hfg
  rw [hfg']

private theorem checkRelHomRaw_eq_true_iff {sig : RelSig} (B I : FinRelStruct sig)
    (vals : List ℕ) :
    checkRelHomRaw B I vals = true ↔
      ∃ H : RelHom I.toRelStruct B.toRelStruct,
        vals = (List.finRange I.size).map fun v : Fin I.size => (H.toFun v : Fin B.size).val := by
  unfold checkRelHomRaw
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨⟨hlen, hlt⟩, hrels⟩
    have hlt' : ∀ v : Fin I.size, vals[v.val]'(by omega) < B.size :=
      fun v => hlt _ (List.getElem_mem (by omega))
    let f : Fin I.size → Fin B.size := fun v => ⟨vals[v.val]'(by omega), hlt' v⟩
    have hf : ∀ (R : sig.Sym) (t : Fin (sig.ar R) → Fin I.size),
        t ∈ I.rels R → (f ∘ t) ∈ B.rels R := by
      intro R t ht
      let idx := FinEnum.equiv (α := sig.Sym) R
      have hR : (FinEnum.equiv (α := sig.Sym)).symm idx = R := Equiv.symm_apply_apply _ R
      have hmem := hrels idx
      rw [finRelStructToRaw_snd_getD I idx, finRelStructToRaw_snd_getD B idx] at hmem
      dsimp only at hmem
      rw [hR] at hmem
      have hmemB := hmem ((List.finRange (sig.ar R)).map fun j => (t j).val)
        (List.mem_map.mpr ⟨t, ht, rfl⟩)
      obtain ⟨tB, htB, heq⟩ := List.mem_map.mp hmemB
      have ht_eq : f ∘ t = tB := by
        funext j
        apply Fin.ext
        have hj := (List.ext_getElem_iff.mp heq).2 j.val (by simp [j.isLt]) (by simp [j.isLt])
        simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta,
          List.getD_eq_getElem?_getD] at hj
        have hget : vals[(t j).val]? = some (vals[(t j).val]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        rw [hget] at hj
        exact hj.symm
      rw [ht_eq]
      exact htB
    refine ⟨⟨f, hf⟩, ?_⟩
    refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 => ?_
    simp [f]
  · rintro ⟨H, rfl⟩
    refine ⟨⟨by simp, fun y hy => ?_⟩, fun idx tup htup => ?_⟩
    · simp only [List.mem_map, List.mem_finRange, true_and] at hy
      obtain ⟨v, rfl⟩ := hy
      exact (H.toFun v : Fin B.size).isLt
    · rw [finRelStructToRaw_snd_getD I idx] at htup
      rw [finRelStructToRaw_snd_getD B idx]
      let R := (FinEnum.equiv (α := sig.Sym)).symm idx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htup
      let fH : Fin I.size → Fin B.size := fun v => H.toFun v
      refine List.mem_map.mpr ⟨fH ∘ t, H.map_rel R t ht, ?_⟩
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      have hj : j < (sig.ar R : ℕ) := by simpa using hj1
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, List.getD_eq_getElem?_getD,
        Function.comp_apply]
      have hget : ((List.finRange I.size).map fun v : Fin I.size =>
          (H.toFun v : Fin B.size).val)[(t ⟨j, hj⟩).val]? =
          some (fH (t ⟨j, hj⟩)).val := by
        rw [List.getElem?_eq_getElem (by simp [(t _).isLt])]
        simp [fH]
      rw [hget]
      rfl

private theorem computableInPolyTime_finRelStructToRaw {sig : RelSig} :
    ComputableInPolyTime (finRelStructToRaw (sig := sig)) (encFinRelStruct sig)
      (encPair encUnary (encList (encList (encList encNat)))) :=
  ComputableInPolyTime.of_eq fun I => (encFinRelStruct_apply sig I).symm

private theorem computableInPolyTime_checkRelHomRaw {sig : RelSig} (B : FinRelStruct sig) :
    ComputableInPolyTime (fun p : FinRelStruct sig × List ℕ => checkRelHomRaw B p.1 p.2)
      (encPair (encFinRelStruct sig) (encList encNat)) encBool := by
  unfold checkRelHomRaw
  have hraw : ComputableInPolyTime (fun p : FinRelStruct sig × List ℕ => finRelStructToRaw p.1)
      (encPair (encFinRelStruct sig) (encList encNat))
      (encPair encUnary (encList (encList (encList encNat)))) :=
    computableInPolyTime_finRelStructToRaw.comp (ComputableInPolyTime.fst _ _)
  have hsize : ComputableInPolyTime (fun p : FinRelStruct sig × List ℕ => p.1.size)
      (encPair (encFinRelStruct sig) (encList encNat)) encUnary :=
    hraw.fst'.of_enc_eq fun p => congrArg encUnary (finRelStructToRaw_fst p.1).symm
  have htables : ComputableInPolyTime
      (fun p : FinRelStruct sig × List ℕ => (finRelStructToRaw p.1).2)
      (encPair (encFinRelStruct sig) (encList encNat)) (encList (encList (encList encNat))) :=
    hraw.snd'
  have hvals : ComputableInPolyTime (fun p : FinRelStruct sig × List ℕ => p.2)
      (encPair (encFinRelStruct sig) (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hlen : ComputableInPolyTime
      (fun p : FinRelStruct sig × List ℕ => decide (p.2.length = p.1.size))
      (encPair (encFinRelStruct sig) (encList encNat)) encBool := by
    have hl := (ComputableInPolyTime.length (enc := encNat)).comp hvals
    have heq : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 = q.2))
        (encPair encUnary encUnary) encBool :=
      (ComputableInLogSpace.unaryEq (.fst encUnary encUnary) (.snd encUnary encUnary))
        |>.computableInPolyTime
    exact heq.comp (hl.prod hsize)
  have hlt : ComputableInPolyTime
      (fun p : FinRelStruct sig × List ℕ => p.2.all fun y => decide (y < B.size))
      (encPair (encFinRelStruct sig) (encList encNat)) encBool := by
    have htest : ComputableInPolyTime (fun q : Unit × ℕ => decide (q.2 < B.size))
        (encPair encUnit encNat) encBool := by
      have hmem : ComputableInPolyTime
          (fun q : Unit × ℕ => (List.range B.size).any fun k => decide (q.2 = k))
          (encPair encUnit encNat) encBool :=
        ComputableInPolyTime.anyConst (List.range B.size) fun k _ => by fun_prop
      exact hmem.of_enc_eq fun q => congrArg encBool (Bool.eq_iff_iff.mpr <| by
        simp only [decide_eq_true_eq, List.any_eq_true, List.mem_range]
        exact ⟨fun h => ⟨q.2, h, rfl⟩, fun ⟨_, hk, heq⟩ => heq ▸ hk⟩)
    exact ComputableInPolyTime.allWith htest (ComputableInPolyTime.const ()) hvals
  have hrelOne : ∀ idx : Fin (FinEnum.card sig.Sym),
      ComputableInPolyTime
        (fun p : FinRelStruct sig × List ℕ =>
          let relB := (finRelStructToRaw B).2.getD idx.val []
          ((finRelStructToRaw p.1).2.getD idx.val []).all fun tup =>
            (tup.map fun v => p.2.getD v 0) ∈ relB)
        (encPair (encFinRelStruct sig) (encList encNat)) encBool := by
    intro idx
    let relB : List (List ℕ) := (finRelStructToRaw B).2.getD idx.val []
    have htbl_idx : ComputableInPolyTime
        (fun p : FinRelStruct sig × List ℕ => (finRelStructToRaw p.1).2.getD idx.val [])
        (encPair (encFinRelStruct sig) (encList encNat)) (encList (encList encNat)) :=
      (ComputableInPolyTime.listGetD (encA := encList (encList encNat)) []).comp
        (htables.prod (ComputableInPolyTime.const idx.val))
    have hmap : ComputableInPolyTime
        (fun q : List ℕ × List ℕ => q.2.map fun v => q.1.getD v 0)
        (encPair (encList encNat) (encList encNat)) (encList encNat) := by
      have hget : ComputableInPolyTime (fun r : List ℕ × ℕ => r.1.getD r.2 0)
          (encPair (encList encNat) encNat) encNat :=
        ComputableInPolyTime.listGetD_binary 0 (ComputableInPolyTime.fst _ _)
          (ComputableInPolyTime.snd _ _)
      exact ComputableInPolyTime.mapWith hget (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _)
    have hmem : ComputableInPolyTime
        (fun q : List ℕ × List ℕ => decide ((q.2.map fun v => q.1.getD v 0) ∈ relB))
        (encPair (encList encNat) (encList encNat)) encBool := by
      have hrelB_c : ComputableInPolyTime (fun _ : List ℕ × List ℕ => relB)
          (encPair (encList encNat) (encList encNat)) (encList (encList encNat)) :=
        ComputableInPolyTime.const relB
      have heq_t : ComputableInPolyTime (fun r : List ℕ × List ℕ => decide (r.1 = r.2))
          (encPair (encList encNat) (encList encNat)) encBool := by
        fun_prop
      have hany := ComputableInPolyTime.anyWith heq_t hmap hrelB_c
      refine hany.of_enc_eq fun q => congrArg encBool (Bool.eq_iff_iff.mpr ?_)
      simp only [decide_eq_true_eq, List.any_eq_true]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, ha, h⟩ => h ▸ ha⟩
    exact ComputableInPolyTime.allWith hmem hvals htbl_idx
  have hrels : ComputableInPolyTime
      (fun p : FinRelStruct sig × List ℕ =>
        (List.finRange (FinEnum.card sig.Sym)).all fun idx =>
          let relB := (finRelStructToRaw B).2.getD idx.val []
          ((finRelStructToRaw p.1).2.getD idx.val []).all fun tup =>
            (tup.map fun v => p.2.getD v 0) ∈ relB)
      (encPair (encFinRelStruct sig) (encList encNat)) encBool :=
    ComputableInPolyTime.allConst (List.finRange (FinEnum.card sig.Sym)) fun idx _ => hrelOne idx
  fun_prop

/-- If `Q` is a polynomial-time decision algorithm solving `PCSP(A, B)`, then
`totalRoundingSearch Q B ∈ TFNP (encFinRelStruct sig)` (`main.tex:3135, 3147`). -/
theorem totalRoundingSearch_mem_TFNP {sig : RelSig} {A B : FinRelStruct sig}
    {Q : FinRelStruct sig → Bool} (hQcomp : ComputableInPolyTime Q (encFinRelStruct sig) encBool)
    (hQ : DecidesPCSP A B Q) :
    totalRoundingSearch Q B ∈ TFNP (encFinRelStruct sig) := by
  let D : Decoder (encList encNat) := Decoder.list Decoder.nat
  let V : FinRelStruct sig × List Bool → Bool := fun x =>
    match x.2 with
    | true :: w =>
      let vals := D.decode w
      decide (encList encNat vals = w) && checkRelHomRaw B x.1 vals
    | [false] => !Q x.1
    | _ => false
  have hV : ComputableInPolyTime V (encPair (encFinRelStruct sig) encBits) encBool := by
    have hD : ComputableInPolyTime D.decode encBits (encList encNat) := D.computableInPolyTime
    have hI : ComputableInPolyTime (fun x : FinRelStruct sig × List Bool => x.1)
        (encPair (encFinRelStruct sig) encBits) (encFinRelStruct sig) :=
      ComputableInPolyTime.fst _ _
    have hw : ComputableInPolyTime (fun x : FinRelStruct sig × List Bool => x.2)
        (encPair (encFinRelStruct sig) encBits) encBits :=
      ComputableInPolyTime.snd _ _
    have htail : ComputableInPolyTime (fun x : FinRelStruct sig × List Bool => x.2.tail)
        (encPair (encFinRelStruct sig) encBits) encBits := by fun_prop
    have hvals : ComputableInPolyTime (fun x : FinRelStruct sig × List Bool => D.decode x.2.tail)
        (encPair (encFinRelStruct sig) encBits) (encList encNat) := hD.comp htail
    have hreenc : ComputableInPolyTime
        (fun x : FinRelStruct sig × List Bool => encList encNat (D.decode x.2.tail))
        (encPair (encFinRelStruct sig) encBits) encBits :=
      ComputableInPolyTime.encoding_comp hvals
    have heq_w : ComputableInPolyTime
        (fun x : FinRelStruct sig × List Bool =>
          decide (encList encNat (D.decode x.2.tail) = x.2.tail))
        (encPair (encFinRelStruct sig) encBits) encBool := by fun_prop
    have hchk : ComputableInPolyTime
        (fun x : FinRelStruct sig × List Bool => checkRelHomRaw B x.1 (D.decode x.2.tail))
        (encPair (encFinRelStruct sig) encBits) encBool :=
      (computableInPolyTime_checkRelHomRaw B).comp (hI.prod hvals)
    have htrueBranch : ComputableInPolyTime
        (fun x : FinRelStruct sig × List Bool =>
          decide (encList encNat (D.decode x.2.tail) = x.2.tail) &&
            checkRelHomRaw B x.1 (D.decode x.2.tail))
        (encPair (encFinRelStruct sig) encBits) encBool := by fun_prop
    have hfalseBranch : ComputableInPolyTime
        (fun x : FinRelStruct sig × List Bool => x.2.tail.isEmpty && !Q x.1)
        (encPair (encFinRelStruct sig) encBits) encBool := by fun_prop
    have hcomb : ComputableInPolyTime
        (fun x : FinRelStruct sig × List Bool =>
          if x.2.isEmpty then false
          else if x.2.headD false then
            decide (encList encNat (D.decode x.2.tail) = x.2.tail) &&
              checkRelHomRaw B x.1 (D.decode x.2.tail)
          else x.2.tail.isEmpty && !Q x.1)
        (encPair (encFinRelStruct sig) encBits) encBool := by fun_prop
    exact hcomb.of_enc_eq fun ⟨I, w⟩ => congrArg encBool <| by
      cases w with
      | nil => rfl
      | cons b rest =>
        cases b with
        | true => rfl
        | false =>
          cases rest with
          | nil => simp [V]
          | cons _ _ => simp [V]
  -- Polynomial balance: every encoded homomorphism has length
  -- `≤ (2 * Nat.size B.size + 1) * I.size`.
  have hbal : ∃ p : Polynomial ℕ, ∀ I w, totalRoundingSearch Q B I w →
      w.length ≤ p.eval (encFinRelStruct sig I).length := by
    let c := 2 * Nat.size B.size + 1
    refine ⟨Polynomial.C c * Polynomial.X + Polynomial.C 2, fun I w hw => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    cases w with
    | nil => exact hw.elim
    | cons b rest =>
      cases b with
      | false =>
        cases rest with
        | nil => simp
        | cons _ _ => exact hw.elim
      | true =>
        obtain ⟨H, rfl⟩ := hw
        have hlen_hom : (encRelHom B H).length ≤ c * I.size := by
          unfold encRelHom
          have hbound : ∀ l : List ℕ, (∀ y ∈ l, y < B.size) →
              (encList encNat l).length ≤ c * l.length := by
            intro l hl
            induction l with
            | nil => simp
            | cons y ys ih =>
              rw [encList_cons, List.length_append, length_frame, List.length_cons, Nat.mul_succ]
              have hy : (encNat y).length ≤ Nat.size B.size := by
                rw [encNat_apply, Nat.size_eq_bits_len]
                exact Nat.size_le_size (hl y List.mem_cons_self).le
              have hys := ih fun z hz => hl z (List.mem_cons_of_mem y hz)
              omega
          have h1 := hbound ((List.finRange I.size).map fun v : Fin I.size =>
              (H.toFun v : Fin B.size).val) (fun y hy => by
            simp only [List.mem_map, List.mem_finRange, true_and] at hy
            obtain ⟨v, rfl⟩ := hy
            exact (H.toFun v : Fin B.size).isLt)
          rw [List.length_map, List.length_finRange] at h1
          exact h1
        have hIsize : I.size ≤ (encFinRelStruct sig I).length := by
          rw [encFinRelStruct_apply, length_encPair, finRelStructToRaw_fst, encUnary_apply,
            List.length_replicate]
          omega
        simp only [List.length_cons]
        have hmul := Nat.mul_le_mul_left c hIsize
        omega
  refine ⟨⟨hbal, V, hV, fun I w => ?_⟩, fun I => ?_⟩
  · cases w with
    | nil => simp [totalRoundingSearch, V]
    | cons b rest =>
      cases b with
      | false =>
        cases rest with
        | nil => simp [totalRoundingSearch, V]
        | cons _ _ => simp [totalRoundingSearch, V]
      | true =>
        simp only [totalRoundingSearch, V, Bool.and_eq_true, decide_eq_true_eq,
          checkRelHomRaw_eq_true_iff]
        constructor
        · rintro ⟨H, rfl⟩
          have hdec : D.decode (encRelHom B H) =
              (List.finRange I.size).map fun v : Fin I.size => (H.toFun v : Fin B.size).val :=
            D.decode_enc _
          exact ⟨by rw [hdec]; rfl, H, hdec⟩
        · rintro ⟨heq, H, hval⟩
          refine ⟨H, ?_⟩
          rw [← heq, hval]
          rfl
  · cases hQI : Q I with
    | false => exact ⟨[false], hQI⟩
    | true =>
      obtain ⟨H⟩ := hQ.2 I hQI
      exact ⟨true :: encRelHom B H, H, rfl⟩

/-- If `Q` decides `PCSP(A, B)` in polynomial time, then `sPCSP(A, B)` (with promise/rejection
semantics) reduces via a generalized many-one reduction to `totalRoundingSearch Q B`
(`main.tex:3147`). -/
theorem genManyOneRed_sPCSP_totalRoundingSearch {sig : RelSig} {A B : FinRelStruct sig}
    {Q : FinRelStruct sig → Bool} (hQ : DecidesPCSP A B Q) :
    GenManyOneRed (encFinRelStruct sig) (encFinRelStruct sig)
      (ValidPromiseAnswer (sPCSP A.toRelStruct B))
      (ValidStdAnswer (totalRoundingSearch Q B)) := by
  let g : FinRelStruct sig × Option (List Bool) → Option (List Bool) := fun x =>
    match x.2 with
    | some (true :: w) => some w
    | _ => none
  have hg : ComputableInPolyTime g
      (encPair (encFinRelStruct sig) (encOption encBits)) (encOption encBits) := by
    have hcomb : ComputableInPolyTime
        (fun x : FinRelStruct sig × Option (List Bool) =>
          if x.2.isSome then
            let w := x.2.getD []
            if !w.isEmpty && w.headD false then some w.tail else none
          else none)
        (encPair (encFinRelStruct sig) (encOption encBits)) (encOption encBits) := by fun_prop
    exact hcomb.of_enc_eq fun ⟨I, o⟩ => congrArg (encOption encBits) <| by
      cases o with
      | none => rfl
      | some w =>
        cases w with
        | nil => rfl
        | cons b rest => cases b <;> rfl
  refine ⟨id, g, ComputableInPolyTime.id', hg, fun I ans hans => ?_⟩
  cases ans with
  | none =>
    cases hQI : Q I with
    | false =>
      change ¬ HasHom I.toRelStruct A.toRelStruct
      intro hIA
      exact Bool.false_ne_true (hQI.symm.trans (hQ.1 I hIA))
    | true =>
      obtain ⟨H⟩ := hQ.2 I hQI
      exact (hans ⟨true :: encRelHom B H, H, rfl⟩).elim
  | some w =>
    cases w with
    | nil => exact hans.elim
    | cons b rest =>
      cases b with
      | true => exact hans
      | false =>
        cases rest with
        | cons _ _ => exact hans.elim
        | nil =>
          change ¬ HasHom I.toRelStruct A.toRelStruct
          intro hIA
          exact Bool.false_ne_true (hans.symm.trans (hQ.1 I hIA))

/-- **Section 7 Discussion Theorem** (`main.tex:3143-3148`):
Let `(A, B)` be a finite template for which `PCSP(A, B)` has a polynomial-time decision algorithm.
Suppose `NP encBits ≠ coNP encBits`. Then `sPCSP(A, B)` is not `FNP`-hard under generalized
many-one reductions. In particular, if `sPCSP(A, B)` is not solvable in polynomial time, then it
is `FNP`-intermediate (neither in `FP` nor `FNP`-hard). -/
theorem not_fnpHard_sPCSP_of_polyDecision {sig : RelSig} {A B : FinRelStruct sig}
    (hdec : ∃ Q : FinRelStruct sig → Bool,
      ComputableInPolyTime Q (encFinRelStruct sig) encBool ∧ DecidesPCSP A B Q)
    (hne : NP encBits ≠ coNP encBits) :
    ¬ FNPHardGenManyOne (encFinRelStruct sig) (ValidPromiseAnswer (sPCSP A.toRelStruct B)) := by
  intro hHard
  obtain ⟨Q, hQcomp, hQ⟩ := hdec
  have hTFNP : totalRoundingSearch Q B ∈ TFNP (encFinRelStruct sig) :=
    totalRoundingSearch_mem_TFNP hQcomp hQ
  have hHardTot : FNPHardGenManyOne (encFinRelStruct sig)
      (ValidStdAnswer (totalRoundingSearch Q B)) := fun encA R hR =>
    (hHard encA R hR).trans (genManyOneRed_sPCSP_totalRoundingSearch hQ)
  exact hne (NP_eq_coNP_of_genManyOneHard_TFNP hTFNP hHardTot encBits)

end Papers.arxiv_2504_04639
