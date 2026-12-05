module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.ArithmeticCircuits
public import Papers.arxiv_2502_12939.LayeredTreeNodes
public import Papers.arxiv_2502_12939.SemiringFOExt
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.EquivFin

/-!
# Direction 2 of Theorem `thm:fo_aco`: `FAC⁰_K[O] ⊆ FO_K(O, Arb_K)`

This module formalizes the converse inclusion of Theorem `thm:fo_aco` (`main.tex:1795-1863`):
every function in `FAC⁰_K[O]` is definable on encoded finite ordered `K`-interpretations by a
single `FO(O, Arb_K)` sentence using constant-depth layered trees (`lem:circ_trees`) and built-in
relations in `Arb_K`.
-/

namespace Papers.arxiv_2502_12939

universe u

section DirectionTwo

private theorem sum_embedding_indicator {K : Type u} [CommSemiring K] {α β : Type*}
    [Fintype α] [Fintype β] (e : α ↪ β) [DecidablePred fun a : β => ∃ u : α, e u = a]
    (g : α → K) :
    (∑ a : β, if h : ∃ u : α, e u = a then g h.choose else 0) =
      ∑ u : α, g u := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
  · rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hex : ∃ u' : α, e u' = e u := ⟨u, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg g (e.injective hex.choose_spec)
  · intro a _ ha
    have hnot : ¬ ∃ u : α, e u = a := by
      rintro ⟨u, rfl⟩
      exact ha (Finset.mem_image_of_mem e (Finset.mem_univ u))
    simp only [hnot, ↓reduceDIte]

private theorem prod_embedding_indicator {K : Type u} [CommSemiring K] {α β : Type*}
    [Fintype α] [Fintype β] (e : α ↪ β) [DecidablePred fun a : β => ∃ u : α, e u = a]
    (g : α → K) :
    (∏ a : β, if h : ∃ u : α, e u = a then g h.choose else 1) =
      ∏ u : α, g u := by
  classical
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image e))]
  · rw [Finset.prod_image (fun _ _ _ _ h => e.injective h)]
    refine Finset.prod_congr rfl fun u _ => ?_
    have hex : ∃ u' : α, e u' = e u := ⟨u, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg g (e.injective hex.choose_spec)
  · intro a _ ha
    have hnot : ¬ ∃ u : α, e u = a := by
      rintro ⟨u, rfl⟩
      exact ha (Finset.mem_image_of_mem e (Finset.mem_univ u))
    simp only [hnot, ↓reduceDIte]

/-- Bundled parameters for the Direction 2 sentence construction. -/
structure DirTwoSpec (K : Type u) [CommSemiring K] (bo : BranchOrder K) where
  τ : RelVocab
  O : Set RelOp
  f : List K → K
  D : ℕ
  q : ℕ
  T : (n : ℕ) → LayeredTree K O n D
  hnode_le : ∀ m ≥ 2, (T (encLength τ m)).nodeCount ≤ m ^ q
  hevalT : ∀ xs : List K, f xs = (T xs.length).eval bo (fun i => xs[i.1]'i.isLt)

namespace DirTwoSpec

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K} (S : DirTwoSpec K bo)

private def N1 : ℕ := (S.T (encLength S.τ 1)).nodeCount

private def numSig : ℕ := 18 + 2 * S.τ.numRels + S.N1

private def relIdx : RelOp → ℕ
  | .eq => 0 | .neq => 1 | .le => 2 | .nle => 3

/-- Built-in relational vocabulary `σ` (independent of domain size `m`). -/
private def sigma : RelVocab where
  numRels := S.numSig
  arity P :=
    if P.val < 6 then 0
    else if P.val < 11 then S.q
    else if P.val < 14 then S.q + S.q
    else if _h18 : P.val < 18 then S.q
    else if _h1 : P.val < 18 + S.τ.numRels then S.q + S.τ.arity ⟨P.val - 18, by omega⟩
    else if _h2 : P.val < 18 + 2 * S.τ.numRels then
      S.q + S.τ.arity ⟨P.val - (18 + S.τ.numRels), by omega⟩
    else 0

private def symIsZero : Fin S.sigma.numRels := ⟨0, by dsimp only [sigma]; unfold numSig; omega⟩
private def symIsOne : Fin S.sigma.numRels := ⟨1, by dsimp only [sigma]; unfold numSig; omega⟩
private def symIsGe2 : Fin S.sigma.numRels := ⟨2, by dsimp only [sigma]; unfold numSig; omega⟩
private def symZero : Fin S.sigma.numRels := ⟨3, by dsimp only [sigma]; unfold numSig; omega⟩
private def symOne : Fin S.sigma.numRels := ⟨4, by dsimp only [sigma]; unfold numSig; omega⟩
private def symOutZero : Fin S.sigma.numRels := ⟨5, by dsimp only [sigma]; unfold numSig; omega⟩
private def symIsConst : Fin S.sigma.numRels := ⟨6, by dsimp only [sigma]; unfold numSig; omega⟩
private def symConstVal : Fin S.sigma.numRels := ⟨7, by dsimp only [sigma]; unfold numSig; omega⟩
private def symIsAdd : Fin S.sigma.numRels := ⟨8, by dsimp only [sigma]; unfold numSig; omega⟩
private def symIsMul : Fin S.sigma.numRels := ⟨9, by dsimp only [sigma]; unfold numSig; omega⟩
private def symIsRoot : Fin S.sigma.numRels := ⟨10, by dsimp only [sigma]; unfold numSig; omega⟩
private def symEdge : Fin S.sigma.numRels := ⟨11, by dsimp only [sigma]; unfold numSig; omega⟩
private def symLeft : Fin S.sigma.numRels := ⟨12, by dsimp only [sigma]; unfold numSig; omega⟩
private def symRight : Fin S.sigma.numRels := ⟨13, by dsimp only [sigma]; unfold numSig; omega⟩
private def symIsRel (op : RelOp) : Fin S.sigma.numRels :=
  ⟨14 + relIdx op,
    by dsimp only [sigma]; unfold numSig; cases op <;> simp [relIdx]; all_goals omega⟩
private def symInPos (R : Fin S.τ.numRels) : Fin S.sigma.numRels :=
  ⟨18 + R.val, by dsimp only [sigma]; unfold numSig; have := R.isLt; omega⟩
private def symInNeg (R : Fin S.τ.numRels) : Fin S.sigma.numRels :=
  ⟨18 + S.τ.numRels + R.val, by dsimp only [sigma]; unfold numSig; have := R.isLt; omega⟩
private def symConstOne (u : Fin S.N1) : Fin S.sigma.numRels :=
  ⟨18 + 2 * S.τ.numRels + u.val, by dsimp only [sigma]; unfold numSig; have := u.isLt; omega⟩

private theorem harIsZero : S.sigma.arity S.symIsZero = 0 := rfl
private theorem harIsOne : S.sigma.arity S.symIsOne = 0 := rfl
private theorem harIsGe2 : S.sigma.arity S.symIsGe2 = 0 := rfl
private theorem harZero : S.sigma.arity S.symZero = 0 := rfl
private theorem harOne : S.sigma.arity S.symOne = 0 := rfl
private theorem harOutZero : S.sigma.arity S.symOutZero = 0 := rfl
private theorem harIsConst : S.sigma.arity S.symIsConst = S.q := rfl
private theorem harConstVal : S.sigma.arity S.symConstVal = S.q := rfl
private theorem harIsAdd : S.sigma.arity S.symIsAdd = S.q := rfl
private theorem harIsMul : S.sigma.arity S.symIsMul = S.q := rfl
private theorem harIsRoot : S.sigma.arity S.symIsRoot = S.q := rfl
private theorem harEdge : S.sigma.arity S.symEdge = S.q + S.q := rfl
private theorem harLeft : S.sigma.arity S.symLeft = S.q + S.q := rfl
private theorem harRight : S.sigma.arity S.symRight = S.q + S.q := rfl
private theorem harIsRel (op : RelOp) : S.sigma.arity (S.symIsRel op) = S.q := by
  cases op <;> rfl
private theorem harInPos (R : Fin S.τ.numRels) :
    S.sigma.arity (S.symInPos R) = S.q + S.τ.arity R := by
  have hR := R.isLt
  simp only [sigma, symInPos]
  split_ifs <;> try omega
  congr 2; ext; simp
private theorem harInNeg (R : Fin S.τ.numRels) :
    S.sigma.arity (S.symInNeg R) = S.q + S.τ.arity R := by
  have hR := R.isLt
  simp only [sigma, symInNeg]
  split_ifs <;> try omega
  congr 2; ext; simp
private theorem harConstOne (u : Fin S.N1) : S.sigma.arity (S.symConstOne u) = 0 := by
  simp only [sigma, symConstOne]
  split_ifs <;> omega

private noncomputable def e1 : (S.T (encLength S.τ 1)).Nodes ≃ Fin S.N1 :=
  (@Fintype.equivFin _ (LayeredTree.instFintypeNodes _)).trans
    (finCongr (LayeredTree.card_nodes _))

private noncomputable def encNode (m : ℕ) (hm : 2 ≤ m) :
    (S.T (encLength S.τ m)).Nodes ↪ (Fin S.q → Fin m) :=
  let eM : (S.T (encLength S.τ m)).Nodes ≃ Fin (S.T (encLength S.τ m)).nodeCount :=
    (@Fintype.equivFin _ (LayeredTree.instFintypeNodes _)).trans
      (finCongr (LayeredTree.card_nodes _))
  (eM.toEmbedding.trans (Fin.castLEEmb (S.hnode_le m hm))).trans (finPowEquiv m S.q).toEmbedding

private noncomputable def decNode (m : ℕ) (hm : 2 ≤ m) (x : Fin S.q → Fin m) :
    Option (S.T (encLength S.τ m)).Nodes := by
  classical
  exact if h : ∃ u, S.encNode m hm u = x then some h.choose else none

private theorem decNode_encNode (m : ℕ) (hm : 2 ≤ m) (u : (S.T (encLength S.τ m)).Nodes) :
    S.decNode m hm (S.encNode m hm u) = some u := by
  classical
  have hex : ∃ u', S.encNode m hm u' = S.encNode m hm u := ⟨u, rfl⟩
  unfold decNode
  simp only [hex, ↓reduceDIte]
  congr 1
  exact (S.encNode m hm).injective hex.choose_spec

private theorem decNode_none (m : ℕ) (hm : 2 ≤ m) (x : Fin S.q → Fin m)
    (hnot : ¬ ∃ u, S.encNode m hm u = x) : S.decNode m hm x = none := by
  classical
  unfold decNode
  simp only [hnot, ↓reduceDIte]

private theorem decNode_some (m : ℕ) (hm : 2 ≤ m) (x : Fin S.q → Fin m)
    (hex : ∃ u, S.encNode m hm u = x) : S.decNode m hm x = some hex.choose := by
  classical
  unfold decNode
  simp only [hex, ↓reduceDIte]

private noncomputable def rhoRel (op : RelOp) (m : ℕ) (hm : 2 ≤ m)
    (l : Literal S.sigma (Fin m)) (hPeq : l.rel = S.symIsRel op) : K := by
  classical
  exact match S.decNode m hm (fun j => l.args (Fin.cast (hPeq ▸ S.harIsRel op).symm j)) with
  | some u => if (S.T (encLength S.τ m)).nodeKind u = .rel op then 1 else 0
  | none => 0

/-- Built-in interpretation `ρ : BuiltInInterp S.sigma K`. -/
private noncomputable def rho : BuiltInInterp S.sigma K := fun m l => by
  classical
  let P := l.rel
  exact
    if hlt9 : P.val < 9 then
      if hlt5 : P.val < 5 then
        if hlt2 : P.val < 2 then
          if P.val = 0 then (if m = 0 then 1 else 0) else (if m = 1 then 1 else 0)
        else if P.val = 2 then (if 2 ≤ m then 1 else 0)
        else if P.val = 3 then 0 else 1
      else if hlt7 : P.val < 7 then
        if h6 : P.val = 6 then
          if hm : 2 ≤ m then
            have hPeq : P = S.symIsConst := Fin.ext h6
            match S.decNode m hm (fun j => l.args (Fin.cast (hPeq ▸ S.harIsConst).symm j)) with
            | some u => match (S.T (encLength S.τ m)).nodeKind u with | .const _ => 1 | _ => 0
            | none => 0
          else 0
        else S.f []
      else if h7 : P.val = 7 then
        if hm : 2 ≤ m then
          have hPeq : P = S.symConstVal := Fin.ext h7
          match S.decNode m hm (fun j => l.args (Fin.cast (hPeq ▸ S.harConstVal).symm j)) with
          | some u => match (S.T (encLength S.τ m)).nodeKind u with | .const c => c | _ => 0
          | none => 0
        else 0
      else
        if hm : 2 ≤ m then
          have hPeq : P = S.symIsAdd := Fin.ext (show P.val = 8 by omega)
          match S.decNode m hm (fun j => l.args (Fin.cast (hPeq ▸ S.harIsAdd).symm j)) with
          | some u => match (S.T (encLength S.τ m)).nodeKind u with | .add => 1 | _ => 0
          | none => 0
        else 0
    else if hlt18 : P.val < 18 then
      if hlt14 : P.val < 14 then
        if hlt11 : P.val < 11 then
          if h9 : P.val = 9 then
            if hm : 2 ≤ m then
              have hPeq : P = S.symIsMul := Fin.ext h9
              match S.decNode m hm (fun j => l.args (Fin.cast (hPeq ▸ S.harIsMul).symm j)) with
              | some u => match (S.T (encLength S.τ m)).nodeKind u with | .mul => 1 | _ => 0
              | none => 0
            else 0
          else
            if hm : 2 ≤ m then
              have hPeq : P = S.symIsRoot := Fin.ext (show P.val = 10 by omega)
              match S.decNode m hm (fun j => l.args (Fin.cast (hPeq ▸ S.harIsRoot).symm j)) with
              | some u => if u = (S.T (encLength S.τ m)).rootNode then 1 else 0
              | none => 0
            else 0
        else if h11 : P.val = 11 then
          if hm : 2 ≤ m then
            have hPeq : P = S.symEdge := Fin.ext h11
            let xy := fun j => l.args (Fin.cast (hPeq ▸ S.harEdge).symm j)
            let isE : Prop :=
              match S.decNode m hm (fun j => xy (Fin.castAdd S.q j)),
                    S.decNode m hm (fun j => xy (Fin.natAdd S.q j)) with
              | some u, some v => (S.T (encLength S.τ m)).isChild u v
              | _, _ => False
            if l.pos then (if isE then 1 else 0) else (if isE then 0 else 1)
          else 0
        else if h12 : P.val = 12 then
          if hm : 2 ≤ m then
            have hPeq : P = S.symLeft := Fin.ext h12
            let xy := fun j => l.args (Fin.cast (hPeq ▸ S.harLeft).symm j)
            match S.decNode m hm (fun j => xy (Fin.castAdd S.q j)),
                  S.decNode m hm (fun j => xy (Fin.natAdd S.q j)) with
            | some u, some v => if (S.T (encLength S.τ m)).isLeftChild u v then 1 else 0
            | _, _ => 0
          else 0
        else
          if hm : 2 ≤ m then
            have hPeq : P = S.symRight := Fin.ext (show P.val = 13 by omega)
            let xy := fun j => l.args (Fin.cast (hPeq ▸ S.harRight).symm j)
            match S.decNode m hm (fun j => xy (Fin.castAdd S.q j)),
                  S.decNode m hm (fun j => xy (Fin.natAdd S.q j)) with
            | some u, some v => if (S.T (encLength S.τ m)).isRightChild u v then 1 else 0
            | _, _ => 0
          else 0
      else if hlt16 : P.val < 16 then
        if h14 : P.val = 14 then
          if hm : 2 ≤ m then S.rhoRel .eq m hm l (Fin.ext h14) else 0
        else
          if hm : 2 ≤ m then S.rhoRel .neq m hm l (Fin.ext (show P.val = 15 by omega)) else 0
      else if h16 : P.val = 16 then
        if hm : 2 ≤ m then S.rhoRel .le m hm l (Fin.ext h16) else 0
      else
        if hm : 2 ≤ m then S.rhoRel .nle m hm l (Fin.ext (show P.val = 17 by omega)) else 0
    else if hPinP : P.val < 18 + S.τ.numRels then
      if hm : 2 ≤ m then
        let R : Fin S.τ.numRels := ⟨P.val - 18, by omega⟩
        have hPR : P = S.symInPos R := by ext; simp [symInPos, R]; omega
        let xy := fun j => l.args (Fin.cast (hPR ▸ S.harInPos R).symm j)
        match S.decNode m hm (fun j => xy (Fin.castAdd (S.τ.arity R) j)) with
        | some u =>
          match (S.T (encLength S.τ m)).nodeKind u with
          | .input idx =>
            let lit := decodeLiteralIndex S.τ (by omega : 0 < m) idx
            if lit = ⟨R, true, fun j => xy (Fin.natAdd S.q j)⟩ then 1 else 0
          | _ => 0
        | none => 0
      else 0
    else if hPinN : P.val < 18 + 2 * S.τ.numRels then
      if hm : 2 ≤ m then
        let R : Fin S.τ.numRels := ⟨P.val - (18 + S.τ.numRels), by omega⟩
        have hPR : P = S.symInNeg R := by ext; simp [symInNeg, R]; omega
        let xy := fun j => l.args (Fin.cast (hPR ▸ S.harInNeg R).symm j)
        match S.decNode m hm (fun j => xy (Fin.castAdd (S.τ.arity R) j)) with
        | some u =>
          match (S.T (encLength S.τ m)).nodeKind u with
          | .input idx =>
            let lit := decodeLiteralIndex S.τ (by omega : 0 < m) idx
            if lit = ⟨R, false, fun j => xy (Fin.natAdd S.q j)⟩ then 1 else 0
          | _ => 0
        | none => 0
      else 0
    else
      have hPlt : P.val < S.numSig := P.isLt
      let idx : Fin S.N1 := ⟨P.val - (18 + 2 * S.τ.numRels), by unfold numSig at hPlt; omega⟩
      match (S.T (encLength S.τ 1)).nodeKind (S.e1.symm idx) with
      | .const c => c
      | _ => 0

private theorem rho_isZero (m : ℕ) (a : Fin (S.sigma.arity S.symIsZero) → Fin m) :
    S.rho m ⟨S.symIsZero, true, a⟩ = if m = 0 then 1 else 0 := by
  classical
  simp only [rho, symIsZero, show (0 : ℕ) < 9 by decide, show (0 : ℕ) < 5 by decide,
    show (0 : ℕ) < 2 by decide, ↓reduceDIte, ↓reduceIte]

private theorem rho_isOne (m : ℕ) (a : Fin (S.sigma.arity S.symIsOne) → Fin m) :
    S.rho m ⟨S.symIsOne, true, a⟩ = if m = 1 then 1 else 0 := by
  classical
  simp only [rho, symIsOne, show (1 : ℕ) < 9 by decide, show (1 : ℕ) < 5 by decide,
    show (1 : ℕ) < 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte, ↓reduceIte]

private theorem rho_isGe2 (m : ℕ) (a : Fin (S.sigma.arity S.symIsGe2) → Fin m) :
    S.rho m ⟨S.symIsGe2, true, a⟩ = if 2 ≤ m then 1 else 0 := by
  classical
  simp only [rho, symIsGe2, show (2 : ℕ) < 9 by decide, show (2 : ℕ) < 5 by decide,
    show ¬ (2 : ℕ) < 2 by decide, ↓reduceDIte, ↓reduceIte]

private theorem rho_zero (m : ℕ) (a : Fin (S.sigma.arity S.symZero) → Fin m) :
    S.rho m ⟨S.symZero, true, a⟩ = 0 := by
  classical
  simp only [rho, symZero, show (3 : ℕ) < 9 by decide, show (3 : ℕ) < 5 by decide,
    show ¬ (3 : ℕ) < 2 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceDIte, ↓reduceIte]

private theorem rho_one (m : ℕ) (a : Fin (S.sigma.arity S.symOne) → Fin m) :
    S.rho m ⟨S.symOne, true, a⟩ = 1 := by
  classical
  simp only [rho, symOne, show (4 : ℕ) < 9 by decide, show (4 : ℕ) < 5 by decide,
    show ¬ (4 : ℕ) < 2 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
    ↓reduceDIte, ↓reduceIte]

private theorem rho_outZero (m : ℕ) (a : Fin (S.sigma.arity S.symOutZero) → Fin m) :
    S.rho m ⟨S.symOutZero, true, a⟩ = S.f [] := by
  classical
  simp only [rho, symOutZero, show (5 : ℕ) < 9 by decide, show ¬ (5 : ℕ) < 5 by decide,
    show (5 : ℕ) < 7 by decide, show (5 : ℕ) ≠ 6 by decide, ↓reduceDIte]

private theorem rho_isConst (m : ℕ) (hm : 2 ≤ m) (a : Fin S.q → Fin m) :
    S.rho m ⟨S.symIsConst, true, fun j => a (Fin.cast S.harIsConst j)⟩ =
      match S.decNode m hm a with
      | some u => match (S.T (encLength S.τ m)).nodeKind u with | .const _ => 1 | _ => 0
      | none => 0 := by
  classical
  simp only [rho, symIsConst, show (6 : ℕ) < 9 by decide, show ¬ (6 : ℕ) < 5 by decide,
    show (6 : ℕ) < 7 by decide, hm, ↓reduceDIte]
  exact congrArg (fun x => (match S.decNode m hm x with
    | some u => match (S.T (encLength S.τ m)).nodeKind u with | .const _ => (1 : K) | _ => 0
    | none => 0)) (funext fun j => congrArg a (Fin.ext rfl))

private theorem rho_constVal (m : ℕ) (hm : 2 ≤ m) (a : Fin S.q → Fin m) :
    S.rho m ⟨S.symConstVal, true, fun j => a (Fin.cast S.harConstVal j)⟩ =
      match S.decNode m hm a with
      | some u => match (S.T (encLength S.τ m)).nodeKind u with | .const c => c | _ => 0
      | none => 0 := by
  classical
  simp only [rho, symConstVal, show (7 : ℕ) < 9 by decide, show ¬ (7 : ℕ) < 5 by decide,
    show ¬ (7 : ℕ) < 7 by decide, hm, ↓reduceDIte]
  exact congrArg (fun x => (match S.decNode m hm x with
    | some u => match (S.T (encLength S.τ m)).nodeKind u with | .const c => c | _ => (0 : K)
    | none => 0)) (funext fun j => congrArg a (Fin.ext rfl))

private theorem rho_isAdd (m : ℕ) (hm : 2 ≤ m) (a : Fin S.q → Fin m) :
    S.rho m ⟨S.symIsAdd, true, fun j => a (Fin.cast S.harIsAdd j)⟩ =
      match S.decNode m hm a with
      | some u => match (S.T (encLength S.τ m)).nodeKind u with | .add => 1 | _ => 0
      | none => 0 := by
  classical
  simp only [rho, symIsAdd, show (8 : ℕ) < 9 by decide, show ¬ (8 : ℕ) < 5 by decide,
    show ¬ (8 : ℕ) < 7 by decide, show (8 : ℕ) ≠ 7 by decide, hm, ↓reduceDIte]
  exact congrArg (fun x => (match S.decNode m hm x with
    | some u => match (S.T (encLength S.τ m)).nodeKind u with | .add => (1 : K) | _ => 0
    | none => 0)) (funext fun j => congrArg a (Fin.ext rfl))

private theorem rho_isMul (m : ℕ) (hm : 2 ≤ m) (a : Fin S.q → Fin m) :
    S.rho m ⟨S.symIsMul, true, fun j => a (Fin.cast S.harIsMul j)⟩ =
      match S.decNode m hm a with
      | some u => match (S.T (encLength S.τ m)).nodeKind u with | .mul => 1 | _ => 0
      | none => 0 := by
  classical
  simp only [rho, symIsMul, show ¬ (9 : ℕ) < 9 by decide, show (9 : ℕ) < 18 by decide,
    show (9 : ℕ) < 14 by decide, show (9 : ℕ) < 11 by decide, hm, ↓reduceDIte]
  exact congrArg (fun x => (match S.decNode m hm x with
    | some u => match (S.T (encLength S.τ m)).nodeKind u with | .mul => (1 : K) | _ => 0
    | none => 0)) (funext fun j => congrArg a (Fin.ext rfl))

private theorem rho_isRoot (m : ℕ) (hm : 2 ≤ m) (a : Fin S.q → Fin m) :
    S.rho m ⟨S.symIsRoot, true, fun j => a (Fin.cast S.harIsRoot j)⟩ =
      match S.decNode m hm a with
      | some u => by classical exact if u = (S.T (encLength S.τ m)).rootNode then 1 else 0
      | none => 0 := by
  classical
  simp only [rho, symIsRoot, show ¬ (10 : ℕ) < 9 by decide, show (10 : ℕ) < 18 by decide,
    show (10 : ℕ) < 14 by decide, show (10 : ℕ) < 11 by decide, show (10 : ℕ) ≠ 9 by decide,
    hm, ↓reduceDIte]
  exact congrArg (fun x => (match S.decNode m hm x with
    | some u => if u = (S.T (encLength S.τ m)).rootNode then (1 : K) else 0
    | none => 0)) (funext fun j => congrArg a (Fin.ext rfl))

private theorem rho_edge (m : ℕ) (hm : 2 ≤ m) (pos : Bool)
    (a : Fin (S.sigma.arity S.symEdge) → Fin m) :
    S.rho m ⟨S.symEdge, pos, a⟩ = by
      classical
      let xy := fun j => a (Fin.cast S.harEdge.symm j)
      let isE : Prop :=
        match S.decNode m hm (fun j => xy (Fin.castAdd S.q j)),
              S.decNode m hm (fun j => xy (Fin.natAdd S.q j)) with
        | some u, some v => (S.T (encLength S.τ m)).isChild u v
        | _, _ => False
      exact if pos then (if isE then 1 else 0) else (if isE then 0 else 1) := by
  classical
  simp only [rho, symEdge, show ¬ (11 : ℕ) < 9 by decide, show (11 : ℕ) < 18 by decide,
    show (11 : ℕ) < 14 by decide, show ¬ (11 : ℕ) < 11 by decide, hm, ↓reduceDIte]

private theorem rho_left (m : ℕ) (hm : 2 ≤ m) (a : Fin (S.sigma.arity S.symLeft) → Fin m) :
    S.rho m ⟨S.symLeft, true, a⟩ = by
      classical
      let xy := fun j => a (Fin.cast S.harLeft.symm j)
      exact match S.decNode m hm (fun j => xy (Fin.castAdd S.q j)),
            S.decNode m hm (fun j => xy (Fin.natAdd S.q j)) with
      | some u, some v => if (S.T (encLength S.τ m)).isLeftChild u v then 1 else 0
      | _, _ => 0 := by
  classical
  simp only [rho, symLeft, show ¬ (12 : ℕ) < 9 by decide, show (12 : ℕ) < 18 by decide,
    show (12 : ℕ) < 14 by decide, show ¬ (12 : ℕ) < 11 by decide,
    show (12 : ℕ) ≠ 11 by decide, hm, ↓reduceDIte]

private theorem rho_right (m : ℕ) (hm : 2 ≤ m) (a : Fin (S.sigma.arity S.symRight) → Fin m) :
    S.rho m ⟨S.symRight, true, a⟩ = by
      classical
      let xy := fun j => a (Fin.cast S.harRight.symm j)
      exact match S.decNode m hm (fun j => xy (Fin.castAdd S.q j)),
            S.decNode m hm (fun j => xy (Fin.natAdd S.q j)) with
      | some u, some v => if (S.T (encLength S.τ m)).isRightChild u v then 1 else 0
      | _, _ => 0 := by
  classical
  simp only [rho, symRight, show ¬ (13 : ℕ) < 9 by decide, show (13 : ℕ) < 18 by decide,
    show (13 : ℕ) < 14 by decide, show ¬ (13 : ℕ) < 11 by decide,
    show (13 : ℕ) ≠ 11 by decide, show (13 : ℕ) ≠ 12 by decide, hm, ↓reduceDIte]

private theorem rho_isRel (op : RelOp) (m : ℕ) (hm : 2 ≤ m) (a : Fin S.q → Fin m) :
    S.rho m ⟨S.symIsRel op, true, fun j => a (Fin.cast (S.harIsRel op) j)⟩ = by
      classical
      exact match S.decNode m hm a with
      | some u => if (S.T (encLength S.τ m)).nodeKind u = .rel op then 1 else 0
      | none => 0 := by
  classical
  cases op with
  | eq =>
    simp only [rho, rhoRel, symIsRel, relIdx, show ¬ (14 : ℕ) < 9 by decide,
      show (14 : ℕ) < 18 by decide, show ¬ (14 : ℕ) < 14 by decide,
      show (14 : ℕ) < 16 by decide, hm, ↓reduceDIte]
    exact congrArg (fun x => (match S.decNode m hm x with
      | some u => if (S.T (encLength S.τ m)).nodeKind u = TreeNodeKind.rel .eq then (1 : K) else 0
      | none => 0)) (funext fun j => congrArg a (Fin.ext rfl))
  | neq =>
    simp only [rho, rhoRel, symIsRel, relIdx, show ¬ (15 : ℕ) < 9 by decide,
      show (15 : ℕ) < 18 by decide, show ¬ (15 : ℕ) < 14 by decide,
      show (15 : ℕ) < 16 by decide, show (15 : ℕ) ≠ 14 by decide, hm, ↓reduceDIte]
    exact congrArg (fun x => (match S.decNode m hm x with
      | some u => if (S.T (encLength S.τ m)).nodeKind u = TreeNodeKind.rel .neq then (1 : K) else 0
      | none => 0)) (funext fun j => congrArg a (Fin.ext rfl))
  | le =>
    simp only [rho, rhoRel, symIsRel, relIdx, show ¬ (16 : ℕ) < 9 by decide,
      show (16 : ℕ) < 18 by decide, show ¬ (16 : ℕ) < 14 by decide,
      show ¬ (16 : ℕ) < 16 by decide, hm, ↓reduceDIte]
    exact congrArg (fun x => (match S.decNode m hm x with
      | some u => if (S.T (encLength S.τ m)).nodeKind u = TreeNodeKind.rel .le then (1 : K) else 0
      | none => 0)) (funext fun j => congrArg a (Fin.ext rfl))
  | nle =>
    simp only [rho, rhoRel, symIsRel, relIdx, show ¬ (17 : ℕ) < 9 by decide,
      show (17 : ℕ) < 18 by decide, show ¬ (17 : ℕ) < 14 by decide,
      show ¬ (17 : ℕ) < 16 by decide, show (17 : ℕ) ≠ 16 by decide, hm, ↓reduceDIte]
    exact congrArg (fun x => (match S.decNode m hm x with
      | some u => if (S.T (encLength S.τ m)).nodeKind u = TreeNodeKind.rel .nle then (1 : K) else 0
      | none => 0)) (funext fun j => congrArg a (Fin.ext rfl))

private theorem rho_in_subst (pos : Bool) {R₁ R₂ : Fin S.τ.numRels} (hR : R₁ = R₂) (m : ℕ)
    (hm : 2 ≤ m) {sym : Fin S.τ.numRels → Fin S.sigma.numRels}
    (har : ∀ R, S.sigma.arity (sym R) = S.q + S.τ.arity R)
    (a : Fin (S.sigma.arity (sym R₂)) → Fin m) (hPR : sym R₂ = sym R₁) :
    (by
      classical
      let xy := fun j => a (Fin.cast (hPR ▸ har R₁).symm j)
      exact match S.decNode m hm (fun j => xy (Fin.castAdd (S.τ.arity R₁) j)) with
      | some u =>
        match (S.T (encLength S.τ m)).nodeKind u with
        | .input idx =>
          if decodeLiteralIndex S.τ (by omega : 0 < m) idx =
              Literal.mk R₁ pos (fun j => xy (Fin.natAdd S.q j)) then (1 : K) else 0
        | _ => 0
      | none => 0) =
    (by
      classical
      let xy := fun j => a (Fin.cast (har R₂).symm j)
      exact match S.decNode m hm (fun j => xy (Fin.castAdd (S.τ.arity R₂) j)) with
      | some u =>
        match (S.T (encLength S.τ m)).nodeKind u with
        | .input idx =>
          if decodeLiteralIndex S.τ (by omega : 0 < m) idx =
              Literal.mk R₂ pos (fun j => xy (Fin.natAdd S.q j)) then (1 : K) else 0
        | _ => 0
      | none => 0) := by
  subst hR; rfl

private theorem rho_inPos (R : Fin S.τ.numRels) (m : ℕ) (hm : 2 ≤ m)
    (a : Fin (S.sigma.arity (S.symInPos R)) → Fin m) :
    S.rho m ⟨S.symInPos R, true, a⟩ = by
      classical
      let xy := fun j => a (Fin.cast (S.harInPos R).symm j)
      exact match S.decNode m hm (fun j => xy (Fin.castAdd (S.τ.arity R) j)) with
      | some u =>
        match (S.T (encLength S.τ m)).nodeKind u with
        | .input idx =>
          let lit := decodeLiteralIndex S.τ (by omega : 0 < m) idx
          if lit = ⟨R, true, fun j => xy (Fin.natAdd S.q j)⟩ then 1 else 0
        | _ => 0
      | none => 0 := by
  classical
  have hRlt := R.isLt
  have hn9 : ¬ 18 + R.val < 9 := by omega
  have hn18 : ¬ 18 + R.val < 18 := by omega
  have hltP : 18 + R.val < 18 + S.τ.numRels := by omega
  simp only [rho, symInPos, hn9, hn18, hltP, hm, ↓reduceDIte]
  exact S.rho_in_subst true (by ext; simp) m hm S.harInPos a (by ext; simp [symInPos])

private theorem rho_inNeg (R : Fin S.τ.numRels) (m : ℕ) (hm : 2 ≤ m)
    (a : Fin (S.sigma.arity (S.symInNeg R)) → Fin m) :
    S.rho m ⟨S.symInNeg R, true, a⟩ = by
      classical
      let xy := fun j => a (Fin.cast (S.harInNeg R).symm j)
      exact match S.decNode m hm (fun j => xy (Fin.castAdd (S.τ.arity R) j)) with
      | some u =>
        match (S.T (encLength S.τ m)).nodeKind u with
        | .input idx =>
          let lit := decodeLiteralIndex S.τ (by omega : 0 < m) idx
          if lit = ⟨R, false, fun j => xy (Fin.natAdd S.q j)⟩ then 1 else 0
        | _ => 0
      | none => 0 := by
  classical
  have hRlt := R.isLt
  have hn9 : ¬ 18 + S.τ.numRels + R.val < 9 := by omega
  have hn18 : ¬ 18 + S.τ.numRels + R.val < 18 := by omega
  have hnP : ¬ 18 + S.τ.numRels + R.val < 18 + S.τ.numRels := by omega
  have hltN : 18 + S.τ.numRels + R.val < 18 + 2 * S.τ.numRels := by omega
  simp only [rho, symInNeg, hn9, hn18, hnP, hltN, hm, ↓reduceDIte]
  exact S.rho_in_subst false (by ext; simp) m hm S.harInNeg a (by ext; simp [symInNeg])

private theorem rho_constOne (u : (S.T (encLength S.τ 1)).Nodes)
    (a : Fin (S.sigma.arity (S.symConstOne (S.e1 u))) → Fin 1) :
    S.rho 1 ⟨S.symConstOne (S.e1 u), true, a⟩ =
      match (S.T (encLength S.τ 1)).nodeKind u with | .const c => c | _ => 0 := by
  classical
  have hn9 : ¬ 18 + 2 * S.τ.numRels + (S.e1 u).val < 9 := by omega
  have hn18 : ¬ 18 + 2 * S.τ.numRels + (S.e1 u).val < 18 := by omega
  have hnP : ¬ 18 + 2 * S.τ.numRels + (S.e1 u).val < 18 + S.τ.numRels := by omega
  have hnN : ¬ 18 + 2 * S.τ.numRels + (S.e1 u).val < 18 + 2 * S.τ.numRels := by omega
  simp only [rho, symConstOne, hn9, hn18, hnP, hnN, ↓reduceDIte]
  have hidx : (⟨18 + 2 * S.τ.numRels + (S.e1 u).val - (18 + 2 * S.τ.numRels), by omega⟩ :
      Fin S.N1) = S.e1 u := by ext; simp
  rw [hidx, Equiv.symm_apply_apply]

/-! ### Formulas `φ_0, ..., φ_D`, `psi1`, `phiGe2`, and Final Sentence `φ` -/

private def zeroAtom : FOExtFormula S.τ S.sigma S.O :=
  .builtInAtom S.symZero fun i => Fin.elim0 (S.harZero ▸ i)

private def atomQ (P : Fin S.sigma.numRels) (hP : S.sigma.arity P = S.q) (base : ℕ) :
    FOExtFormula S.τ S.sigma S.O :=
  .builtInAtom P fun j => base + (Fin.cast hP j).val

private def atomQQ (P : Fin S.sigma.numRels) (hP : S.sigma.arity P = S.q + S.q) (pos : Bool)
    (base₁ base₂ : ℕ) : FOExtFormula S.τ S.sigma S.O :=
  let vs : Fin (S.sigma.arity P) → ℕ := fun j =>
    let j' := Fin.cast hP j
    if _ : j'.val < S.q then base₁ + j'.val else base₂ + (j'.val - S.q)
  if pos then .builtInAtom P vs else .negBuiltInAtom P vs

private def phi0 (base : ℕ) : FOExtFormula S.τ S.sigma S.O :=
  FOExtFormula.bigOr S.zeroAtom fun R : Fin S.τ.numRels =>
    let posTerm : FOExtFormula S.τ S.sigma S.O :=
      FOExtFormula.existsBlock (base + S.q) (S.τ.arity R)
        (.and
          (.builtInAtom (S.symInPos R) fun j =>
            let j' := Fin.cast (S.harInPos R) j
            if _ : j'.val < S.q then base + j'.val else (base + S.q) + (j'.val - S.q))
          (.relAtom R fun i => (base + S.q) + i.val))
    let negTerm : FOExtFormula S.τ S.sigma S.O :=
      FOExtFormula.existsBlock (base + S.q) (S.τ.arity R)
        (.and
          (.builtInAtom (S.symInNeg R) fun j =>
            let j' := Fin.cast (S.harInNeg R) j
            if _ : j'.val < S.q then base + j'.val else (base + S.q) + (j'.val - S.q))
          (.negRelAtom R fun i => (base + S.q) + i.val))
    .or posTerm negTerm

private noncomputable def phiLayer : ℕ → ℕ → FOExtFormula S.τ S.sigma S.O
  | 0, base => S.phi0 base
  | d + 1, base => by
    classical
    let nextBase := base + S.q
    let prev := phiLayer d nextBase
    let tConst := FOExtFormula.and (S.atomQ S.symIsConst S.harIsConst base)
      (S.atomQ S.symConstVal S.harConstVal base)
    let tAdd := FOExtFormula.and (S.atomQ S.symIsAdd S.harIsAdd base)
      (FOExtFormula.existsBlock nextBase S.q
        (.and (S.atomQQ S.symEdge S.harEdge true nextBase base) prev))
    let tMul := FOExtFormula.and (S.atomQ S.symIsMul S.harIsMul base)
      (FOExtFormula.forallBlock nextBase S.q
        (.or (S.atomQQ S.symEdge S.harEdge false nextBase base)
          (.and (S.atomQQ S.symEdge S.harEdge true nextBase base) prev)))
    let relTerm (op : RelOp) : FOExtFormula S.τ S.sigma S.O :=
      if hop : op ∈ S.O then
        .and (S.atomQ (S.symIsRel op) (S.harIsRel op) base)
          (.cmp op hop
            (FOExtFormula.existsBlock nextBase S.q
              (.and (S.atomQQ S.symLeft S.harLeft true nextBase base) prev))
            (FOExtFormula.existsBlock nextBase S.q
              (.and (S.atomQQ S.symRight S.harRight true nextBase base) prev)))
      else S.zeroAtom
    exact .or (.or (.or tConst tAdd) tMul)
      (.or (.or (relTerm .eq) (relTerm .neq)) (.or (relTerm .le) (relTerm .nle)))

private noncomputable def psi1 : FOExtFormula S.τ S.sigma S.O :=
  treeOnFinOneToSentence S.symZero S.symOne S.harZero S.harOne (S.T (encLength S.τ 1))
    (fun u => S.symConstOne (S.e1 u)) (fun u => S.harConstOne (S.e1 u))

private noncomputable def phiGe2 : FOExtFormula S.τ S.sigma S.O :=
  FOExtFormula.existsBlock 0 S.q (.and (S.atomQ S.symIsRoot S.harIsRoot 0) (S.phiLayer S.D 0))

private noncomputable def sentence : FOExtFormula S.τ S.sigma S.O :=
  .or
    (.or
      (.and (.builtInAtom S.symIsZero fun i => Fin.elim0 (S.harIsZero ▸ i))
            (.builtInAtom S.symOutZero fun i => Fin.elim0 (S.harOutZero ▸ i)))
      (.and (.builtInAtom S.symIsOne fun i => Fin.elim0 (S.harIsOne ▸ i)) S.psi1))
    (.and (.builtInAtom S.symIsGe2 fun i => Fin.elim0 (S.harIsGe2 ▸ i)) S.phiGe2)

/-! ### Free-Variable Verification -/

private theorem freeVars_zeroAtom : S.zeroAtom.freeVars = ∅ := by
  ext x
  simp only [zeroAtom, FOExtFormula.freeVars_builtInAtom, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.notMem_empty, iff_false]
  rintro ⟨i, _⟩
  exact Fin.elim0 (S.harZero ▸ i)

private theorem freeVars_atomQ (P : Fin S.sigma.numRels) (hP : S.sigma.arity P = S.q) (base : ℕ) :
    (S.atomQ P hP base).freeVars ⊆ Finset.Ico base (base + S.q) := by
  intro x hx
  simp only [atomQ, FOExtFormula.freeVars_builtInAtom, Finset.mem_image, Finset.mem_univ,
    true_and] at hx
  obtain ⟨j, rfl⟩ := hx
  simp only [Finset.mem_Ico]
  have hj := (Fin.cast hP j).isLt
  omega

private theorem freeVars_atomQQ (P : Fin S.sigma.numRels) (hP : S.sigma.arity P = S.q + S.q)
    (pos : Bool) (b₁ b₂ : ℕ) :
    (S.atomQQ P hP pos b₁ b₂).freeVars ⊆
      Finset.Ico b₁ (b₁ + S.q) ∪ Finset.Ico b₂ (b₂ + S.q) := by
  intro x hx
  have hx' : ∃ j : Fin (S.sigma.arity P),
      (if (Fin.cast hP j).val < S.q then b₁ + (Fin.cast hP j).val
        else b₂ + ((Fin.cast hP j).val - S.q)) = x := by
    cases pos <;> simpa [atomQQ] using hx
  obtain ⟨j, rfl⟩ := hx'
  have hj := (Fin.cast hP j).isLt
  simp only [Finset.mem_union, Finset.mem_Ico]
  split_ifs with hlt
  · left; omega
  · right; omega

private theorem freeVars_phi0 (base : ℕ) : (S.phi0 base).freeVars ⊆ Finset.Ico base (base +
    S.q) := by
  refine freeVars_bigOr_subset
    (by rw [S.freeVars_zeroAtom]; exact Finset.empty_subset _) _ fun R => ?_
  rw [FOExtFormula.freeVars_or]
  refine Finset.union_subset ?_ ?_
  · intro x hx
    rw [freeVars_existsBlock] at hx
    obtain ⟨hx1, hxnot⟩ := hx
    simp only [FOExtFormula.freeVars_and, FOExtFormula.freeVars_builtInAtom,
      FOExtFormula.freeVars_relAtom, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hx1
    rcases hx1 with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · have hj := (Fin.cast (S.harInPos R) j).isLt
      split_ifs at hxnot ⊢ with hlt
      · simp only [Finset.mem_Ico]; omega
      · omega
    · have hi := i.isLt; omega
  · intro x hx
    rw [freeVars_existsBlock] at hx
    obtain ⟨hx1, hxnot⟩ := hx
    simp only [FOExtFormula.freeVars_and, FOExtFormula.freeVars_builtInAtom,
      FOExtFormula.freeVars_negRelAtom, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hx1
    rcases hx1 with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · have hj := (Fin.cast (S.harInNeg R) j).isLt
      split_ifs at hxnot ⊢ with hlt
      · simp only [Finset.mem_Ico]; omega
      · omega
    · have hi := i.isLt; omega

private theorem freeVars_phiLayer : ∀ d base,
    (S.phiLayer d base).freeVars ⊆ Finset.Ico base (base + S.q)
  | 0, base => S.freeVars_phi0 base
  | d + 1, base => by
    classical
    have ih := freeVars_phiLayer d
    have hsub_exists (P : Fin S.sigma.numRels) (hP : S.sigma.arity P = S.q + S.q) :
        (FOExtFormula.existsBlock (base + S.q) S.q
          (.and (S.atomQQ P hP true (base + S.q) base) (S.phiLayer d (base + S.q)))).freeVars ⊆
          Finset.Ico base (base + S.q) := by
      intro x hx
      rw [freeVars_existsBlock] at hx
      obtain ⟨hx1, hxnot⟩ := hx
      simp only [FOExtFormula.freeVars_and, Finset.mem_union] at hx1
      rcases hx1 with h1 | h2
      · have hmem := S.freeVars_atomQQ P hP true (base + S.q) base h1
        simp only [Finset.mem_union, Finset.mem_Ico] at hmem
        rcases hmem with h1' | h2'
        · omega
        · exact Finset.mem_Ico.mpr h2'
      · have hmem := Finset.mem_Ico.mp (ih (base + S.q) h2)
        omega
    have hsub_forall :
        (FOExtFormula.forallBlock (base + S.q) S.q
          (.or (S.atomQQ S.symEdge S.harEdge false (base + S.q) base)
            (.and (S.atomQQ S.symEdge S.harEdge true (base + S.q) base)
              (S.phiLayer d (base + S.q))))).freeVars ⊆
          Finset.Ico base (base + S.q) := by
      intro x hx
      rw [freeVars_forallBlock] at hx
      obtain ⟨hx1, hxnot⟩ := hx
      simp only [FOExtFormula.freeVars_or, FOExtFormula.freeVars_and, Finset.mem_union] at hx1
      rcases hx1 with h1 | h2 | h3
      · have hmem := S.freeVars_atomQQ S.symEdge S.harEdge false (base + S.q) base h1
        simp only [Finset.mem_union, Finset.mem_Ico] at hmem
        rcases hmem with h1' | h2'
        · omega
        · exact Finset.mem_Ico.mpr h2'
      · have hmem := S.freeVars_atomQQ S.symEdge S.harEdge true (base + S.q) base h2
        simp only [Finset.mem_union, Finset.mem_Ico] at hmem
        rcases hmem with h1' | h2'
        · omega
        · exact Finset.mem_Ico.mpr h2'
      · have hmem := Finset.mem_Ico.mp (ih (base + S.q) h3)
        omega
    have hsub_rel (op : RelOp) :
        (if hop : op ∈ S.O then
          FOExtFormula.and (S.atomQ (S.symIsRel op) (S.harIsRel op) base)
            (.cmp op hop
              (FOExtFormula.existsBlock (base + S.q) S.q
                (.and (S.atomQQ S.symLeft S.harLeft true (base + S.q) base)
                  (S.phiLayer d (base + S.q))))
              (FOExtFormula.existsBlock (base + S.q) S.q
                (.and (S.atomQQ S.symRight S.harRight true (base + S.q) base)
                  (S.phiLayer d (base + S.q)))))
        else S.zeroAtom).freeVars ⊆ Finset.Ico base (base + S.q) := by
      split_ifs with hop
      · simp only [FOExtFormula.freeVars_and, FOExtFormula.freeVars_cmp]
        exact Finset.union_subset (S.freeVars_atomQ _ _ base)
          (Finset.union_subset (hsub_exists S.symLeft S.harLeft)
            (hsub_exists S.symRight S.harRight))
      · rw [S.freeVars_zeroAtom]; exact Finset.empty_subset _
    simp only [phiLayer, FOExtFormula.freeVars_or, FOExtFormula.freeVars_and]
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_)
      (Finset.union_subset (Finset.union_subset (hsub_rel .eq) (hsub_rel .neq))
        (Finset.union_subset (hsub_rel .le) (hsub_rel .nle)))
    · exact Finset.union_subset (S.freeVars_atomQ _ _ base) (S.freeVars_atomQ _ _ base)
    · exact Finset.union_subset (S.freeVars_atomQ _ _ base) (hsub_exists S.symEdge S.harEdge)
    · exact Finset.union_subset (S.freeVars_atomQ _ _ base) hsub_forall

private theorem isSentence_sentence : S.sentence.IsSentence := by
  have hfv_nullary (P : Fin S.sigma.numRels) (hP : S.sigma.arity P = 0) :
      (FOExtFormula.builtInAtom (τ := S.τ) (O := S.O) P fun i => Fin.elim0 (hP ▸ i)).freeVars =
        ∅ := by
    ext x
    simp only [FOExtFormula.freeVars_builtInAtom, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    rintro ⟨i, _⟩
    exact Fin.elim0 (hP ▸ i)
  have hfv_ge2 : S.phiGe2.freeVars = ∅ := by
    ext x
    simp only [phiGe2, freeVars_existsBlock, FOExtFormula.freeVars_and, Finset.mem_union,
      Finset.notMem_empty, iff_false]
    rintro ⟨h1 | h2, hnot⟩
    · have hm := Finset.mem_Ico.mp (S.freeVars_atomQ S.symIsRoot S.harIsRoot 0 h1); omega
    · have hm := Finset.mem_Ico.mp (S.freeVars_phiLayer S.D 0 h2); omega
  have hfv_psi1 : S.psi1.freeVars = ∅ :=
    freeVars_treeOnFinOneToSentence (τ := S.τ) (σ := S.sigma) S.symZero S.symOne S.harZero S.harOne
      (S.T (encLength S.τ 1)) (fun u => S.symConstOne (S.e1 u)) (fun u => S.harConstOne (S.e1 u))
  rw [FOExtFormula.isSentence_iff_freeVars]
  simp only [sentence, FOExtFormula.freeVars_or, FOExtFormula.freeVars_and,
    hfv_nullary S.symIsZero S.harIsZero, hfv_nullary S.symOutZero S.harOutZero,
    hfv_nullary S.symIsOne S.harIsOne, hfv_nullary S.symIsGe2 S.harIsGe2,
    hfv_psi1, hfv_ge2, Finset.union_empty]

/-! ### Evaluation Helpers for `m ≥ 2` -/

private theorem eval_nullary {m : ℕ} (π : KInterp S.τ (Fin m) K) (s : ℕ → Option (Fin m))
    (P : Fin S.sigma.numRels) (hP : S.sigma.arity P = 0) :
    (FOExtFormula.builtInAtom (τ := S.τ) (O := S.O) P fun i => Fin.elim0 (hP ▸ i)).evalOpt bo π
      S.rho s = S.rho m ⟨P, true, fun i => Fin.elim0 (hP ▸ i)⟩ := by
  rw [FOExtFormula.evalOpt_builtInAtom]
  split_ifs with h
  · congr 2; funext i; exact Fin.elim0 (hP ▸ i)
  · exact False.elim (h fun i => Fin.elim0 (hP ▸ i))

private theorem eval_zeroAtom {m : ℕ} (π : KInterp S.τ (Fin m) K) (s : ℕ → Option (Fin m)) :
    S.zeroAtom.evalOpt bo π S.rho s = 0 := by
  rw [zeroAtom, S.eval_nullary π s S.symZero S.harZero, S.rho_zero]

private theorem eval_atomQ {m : ℕ} (π : KInterp S.τ (Fin m) K) (P : Fin S.sigma.numRels)
    (hP : S.sigma.arity P = S.q) (base : ℕ) (s : ℕ → Option (Fin m)) (a : Fin S.q → Fin m)
    (hs : ∀ j : Fin S.q, s (base + j.val) = some (a j)) :
    (S.atomQ P hP base).evalOpt bo π S.rho s =
      S.rho m ⟨P, true, fun j => a (Fin.cast hP j)⟩ := by
  have hsome : ∀ j : Fin (S.sigma.arity P), (s (base + (Fin.cast hP j).val)).isSome := fun j => by
    rw [hs (Fin.cast hP j)]; rfl
  rw [atomQ, FOExtFormula.evalOpt_builtInAtom]
  split_ifs
  congr 2; funext j
  exact Option.some.inj ((Option.some_get _).trans (hs (Fin.cast hP j)))

private theorem eval_atomQQ {m : ℕ} (π : KInterp S.τ (Fin m) K) (P : Fin S.sigma.numRels)
    (hP : S.sigma.arity P = S.q + S.q) (pos : Bool) (b₁ b₂ : ℕ) (s : ℕ → Option (Fin m))
    (a₁ a₂ : Fin S.q → Fin m)
    (hs₁ : ∀ j : Fin S.q, s (b₁ + j.val) = some (a₁ j))
    (hs₂ : ∀ j : Fin S.q, s (b₂ + j.val) = some (a₂ j)) :
    (S.atomQQ P hP pos b₁ b₂).evalOpt bo π S.rho s =
      S.rho m ⟨P, pos, fun j =>
        let j' := Fin.cast hP j
        if h : j'.val < S.q then a₁ ⟨j'.val, h⟩ else a₂ ⟨j'.val - S.q, by omega⟩⟩ := by
  have hsome : ∀ j : Fin (S.sigma.arity P),
      (s (if (Fin.cast hP j).val < S.q then b₁ + (Fin.cast hP j).val
        else b₂ + ((Fin.cast hP j).val - S.q))).isSome := fun j => by
    have hj := (Fin.cast hP j).isLt
    split_ifs with hlt
    · rw [hs₁ ⟨_, hlt⟩]; rfl
    · rw [hs₂ ⟨_, by omega⟩]; rfl
  cases pos with
  | true =>
    simp only [atomQQ, ↓reduceIte, FOExtFormula.evalOpt_builtInAtom]
    split_ifs with h
    · congr 2; funext j
      have hj := (Fin.cast hP j).isLt
      by_cases hlt : (Fin.cast hP j).val < S.q
      · simp only [hlt, ↓reduceDIte]
        exact Option.some.inj ((Option.some_get _).trans (hs₁ ⟨_, hlt⟩))
      · simp only [hlt, ↓reduceDIte]
        exact Option.some.inj ((Option.some_get _).trans (hs₂ ⟨_, by omega⟩))
    · exact False.elim (h hsome)
  | false =>
    simp only [atomQQ, Bool.false_eq_true, ↓reduceIte, FOExtFormula.evalOpt_negBuiltInAtom]
    split_ifs with h
    · congr 2; funext j
      have hj := (Fin.cast hP j).isLt
      by_cases hlt : (Fin.cast hP j).val < S.q
      · simp only [hlt, ↓reduceDIte]
        exact Option.some.inj ((Option.some_get _).trans (hs₁ ⟨_, hlt⟩))
      · simp only [hlt, ↓reduceDIte]
        exact Option.some.inj ((Option.some_get _).trans (hs₂ ⟨_, by omega⟩))
    · exact False.elim (h hsome)

private theorem split_left {m : ℕ} (a₁ a₂ : Fin S.q → Fin m) {P : Fin S.sigma.numRels}
    (hP : S.sigma.arity P = S.q + S.q) (j : Fin S.q) :
    (let j' := Fin.cast hP (Fin.cast hP.symm (Fin.castAdd S.q j))
      if h : j'.val < S.q then a₁ ⟨j'.val, h⟩ else a₂ ⟨j'.val - S.q, by omega⟩) = a₁ j := by
  have hcast : Fin.cast hP (Fin.cast hP.symm (Fin.castAdd S.q j)) = Fin.castAdd S.q j := by
    ext; simp
  simp [hcast, j.isLt]

private theorem split_right {m : ℕ} (a₁ a₂ : Fin S.q → Fin m) {P : Fin S.sigma.numRels}
    (hP : S.sigma.arity P = S.q + S.q) (j : Fin S.q) :
    (let j' := Fin.cast hP (Fin.cast hP.symm (Fin.natAdd S.q j))
      if h : j'.val < S.q then a₁ ⟨j'.val, h⟩ else a₂ ⟨j'.val - S.q, by omega⟩) = a₂ j := by
  have hnot : ¬ (Fin.cast hP (Fin.cast hP.symm (Fin.natAdd S.q j))).val < S.q := by simp
  simp only [hnot, ↓reduceDIte]
  congr 1; ext; simp

private theorem eval_phi0 {m : ℕ} (hm : 2 ≤ m) (π : KInterp S.τ (Fin m) K) (base : ℕ)
    (s : ℕ → Option (Fin m)) (v : (S.T (encLength S.τ m)).Nodes)
    (hv : (S.T (encLength S.τ m)).nodeDepth v = 0)
    (hs : ∀ j : Fin S.q, s (base + j.val) = some (S.encNode m hm v j)) :
    (S.phi0 base).evalOpt bo π S.rho s =
      ((S.T (encLength S.τ m)).nodeSubtree v).eval bo
        (fun i => (encodeInterpFin S.τ π)[i.1]'(by rw [encodeInterpFin_length]; exact i.isLt)) := by
  classical
  let t := S.T (encLength S.τ m)
  set xVec : Fin (encLength S.τ m) → K :=
    fun i => (encodeInterpFin S.τ π)[i.1]'(by rw [encodeInterpFin_length]; exact i.isLt)
  obtain ⟨idx, hkind⟩ := t.exists_input_of_nodeDepth_zero v hv
  rw [t.eval_of_nodeKind_input bo v idx xVec hkind]
  set lit₀ := decodeLiteralIndex S.τ (by omega : 0 < m) idx
  have hxidx : xVec idx = π lit₀ :=
    getElem_encodeInterpFin_eq_decodeLiteralIndex S.τ (by omega : 0 < m) idx π
  rw [hxidx]
  dsimp only [phi0]
  rw [evalOpt_bigOr bo π S.rho s (S.eval_zeroAtom π s)]
  have hterm (R : Fin S.τ.numRels) :
      (FOExtFormula.or (O := S.O)
        (FOExtFormula.existsBlock (base + S.q) (S.τ.arity R)
          (.and
            (.builtInAtom (S.symInPos R) fun j =>
              let j' := Fin.cast (S.harInPos R) j
              if _ : j'.val < S.q then base + j'.val else (base + S.q) + (j'.val - S.q))
            (.relAtom R fun i => (base + S.q) + i.val)))
        (FOExtFormula.existsBlock (base + S.q) (S.τ.arity R)
          (.and
            (.builtInAtom (S.symInNeg R) fun j =>
              let j' := Fin.cast (S.harInNeg R) j
              if _ : j'.val < S.q then base + j'.val else (base + S.q) + (j'.val - S.q))
            (.negRelAtom R fun i => (base + S.q) + i.val)))).evalOpt bo π S.rho s =
        (if lit₀.rel = R then π lit₀ else 0) := by
    simp only [FOExtFormula.evalOpt_or, evalOpt_existsBlock]
    have hpos (a : Fin (S.τ.arity R) → Fin m) :
        (FOExtFormula.and (O := S.O)
          (.builtInAtom (S.symInPos R) fun j =>
            let j' := Fin.cast (S.harInPos R) j
            if _ : j'.val < S.q then base + j'.val else (base + S.q) + (j'.val - S.q))
          (.relAtom R fun i => (base + S.q) + i.val)).evalOpt bo π S.rho
          (updateBlock s (base + S.q) a) =
        (if lit₀ = ⟨R, true, a⟩ then π ⟨R, true, a⟩ else 0) := by
      have hsomeB : ∀ j : Fin (S.sigma.arity (S.symInPos R)),
          (updateBlock s (base + S.q) a
            (if _ : (Fin.cast (S.harInPos R) j).val < S.q then
              base + (Fin.cast (S.harInPos R) j).val
            else (base + S.q) + ((Fin.cast (S.harInPos R) j).val - S.q))).isSome := fun j => by
        have hj := (Fin.cast (S.harInPos R) j).isLt
        split_ifs with hlt
        · rw [updateBlock_apply_out _ _ _ (Or.inl (by omega)), hs ⟨_, hlt⟩]; rfl
        · rw [updateBlock_apply_in _ _ _ ⟨_, by omega⟩]; rfl
      have hsomeR : ∀ i : Fin (S.τ.arity R),
          (updateBlock s (base + S.q) a ((base + S.q) + i.val)).isSome := fun i => by
        rw [updateBlock_apply_in]; rfl
      simp only [FOExtFormula.evalOpt_and, FOExtFormula.evalOpt_builtInAtom,
        FOExtFormula.evalOpt_relAtom, hsomeB, hsomeR, implies_true, ↓reduceDIte]
      have hRarg : (fun i : Fin (S.τ.arity R) =>
          (updateBlock s (base + S.q) a ((base + S.q) + i.val)).get (hsomeR i)) = a := by
        funext i; exact Option.some.inj ((Option.some_get _).trans (updateBlock_apply_in _ _ _ i))
      rw [hRarg, S.rho_inPos R m hm]
      have hcastL (j : Fin S.q) : Fin.cast (S.harInPos R)
          (Fin.cast (S.harInPos R).symm (Fin.castAdd (S.τ.arity R) j)) =
          Fin.castAdd (S.τ.arity R) j := by ext; simp
      have hcastR (j : Fin (S.τ.arity R)) : Fin.cast (S.harInPos R)
          (Fin.cast (S.harInPos R).symm (Fin.natAdd S.q j)) = Fin.natAdd S.q j := by ext; simp
      have hxTup : (fun j : Fin S.q => (updateBlock s (base + S.q) a
          (if _ : (Fin.cast (S.harInPos R) (Fin.cast (S.harInPos R).symm
            (Fin.castAdd (S.τ.arity R) j))).val < S.q then
            base + (Fin.cast (S.harInPos R) (Fin.cast (S.harInPos R).symm
              (Fin.castAdd (S.τ.arity R) j))).val
          else (base + S.q) + ((Fin.cast (S.harInPos R) (Fin.cast (S.harInPos R).symm
            (Fin.castAdd (S.τ.arity R) j))).val - S.q))).get
          (hsomeB (Fin.cast (S.harInPos R).symm (Fin.castAdd (S.τ.arity R) j)))) =
          S.encNode m hm v := by
        funext j; simp only [hcastL j, Fin.val_castAdd, j.isLt, ↓reduceDIte]
        exact Option.some.inj ((Option.some_get _).trans
          ((updateBlock_apply_out _ _ _ (Or.inl (by omega))).trans (hs j)))
      have hyTup : (fun j : Fin (S.τ.arity R) => (updateBlock s (base + S.q) a
          (if _ : (Fin.cast (S.harInPos R) (Fin.cast (S.harInPos R).symm
            (Fin.natAdd S.q j))).val < S.q then
            base + (Fin.cast (S.harInPos R) (Fin.cast (S.harInPos R).symm
              (Fin.natAdd S.q j))).val
          else (base + S.q) + ((Fin.cast (S.harInPos R) (Fin.cast (S.harInPos R).symm
            (Fin.natAdd S.q j))).val - S.q))).get
          (hsomeB (Fin.cast (S.harInPos R).symm (Fin.natAdd S.q j)))) = a := by
        funext j; have hnot : ¬ S.q + j.val < S.q := by omega
        have hsub : S.q + j.val - S.q = j.val := by omega
        simp only [hcastR j, Fin.val_natAdd, hnot, ↓reduceDIte, hsub]
        exact Option.some.inj ((Option.some_get _).trans (updateBlock_apply_in _ _ _ j))
      dsimp only
      rw [hxTup, S.decNode_encNode m hm]
      dsimp only
      rw [hkind, hyTup]
      change (if lit₀ = ⟨R, true, a⟩ then 1 else 0) * π ⟨R, true, a⟩ = _
      split_ifs <;> simp
    have hneg (a : Fin (S.τ.arity R) → Fin m) :
        (FOExtFormula.and (O := S.O)
          (.builtInAtom (S.symInNeg R) fun j =>
            let j' := Fin.cast (S.harInNeg R) j
            if _ : j'.val < S.q then base + j'.val else (base + S.q) + (j'.val - S.q))
          (.negRelAtom R fun i => (base + S.q) + i.val)).evalOpt bo π S.rho
          (updateBlock s (base + S.q) a) =
        (if lit₀ = ⟨R, false, a⟩ then π ⟨R, false, a⟩ else 0) := by
      have hsomeB : ∀ j : Fin (S.sigma.arity (S.symInNeg R)),
          (updateBlock s (base + S.q) a
            (if _ : (Fin.cast (S.harInNeg R) j).val < S.q then
              base + (Fin.cast (S.harInNeg R) j).val
            else (base + S.q) + ((Fin.cast (S.harInNeg R) j).val - S.q))).isSome := fun j => by
        have hj := (Fin.cast (S.harInNeg R) j).isLt
        split_ifs with hlt
        · rw [updateBlock_apply_out _ _ _ (Or.inl (by omega)), hs ⟨_, hlt⟩]; rfl
        · rw [updateBlock_apply_in _ _ _ ⟨_, by omega⟩]; rfl
      have hsomeR : ∀ i : Fin (S.τ.arity R),
          (updateBlock s (base + S.q) a ((base + S.q) + i.val)).isSome := fun i => by
        rw [updateBlock_apply_in]; rfl
      simp only [FOExtFormula.evalOpt_and, FOExtFormula.evalOpt_builtInAtom,
        FOExtFormula.evalOpt_negRelAtom, hsomeB, hsomeR, implies_true, ↓reduceDIte]
      have hRarg : (fun i : Fin (S.τ.arity R) =>
          (updateBlock s (base + S.q) a ((base + S.q) + i.val)).get (hsomeR i)) = a := by
        funext i; exact Option.some.inj ((Option.some_get _).trans (updateBlock_apply_in _ _ _ i))
      rw [hRarg, S.rho_inNeg R m hm]
      have hcastL (j : Fin S.q) : Fin.cast (S.harInNeg R)
          (Fin.cast (S.harInNeg R).symm (Fin.castAdd (S.τ.arity R) j)) =
          Fin.castAdd (S.τ.arity R) j := by ext; simp
      have hcastR (j : Fin (S.τ.arity R)) : Fin.cast (S.harInNeg R)
          (Fin.cast (S.harInNeg R).symm (Fin.natAdd S.q j)) = Fin.natAdd S.q j := by ext; simp
      have hxTup : (fun j : Fin S.q => (updateBlock s (base + S.q) a
          (if _ : (Fin.cast (S.harInNeg R) (Fin.cast (S.harInNeg R).symm
            (Fin.castAdd (S.τ.arity R) j))).val < S.q then
            base + (Fin.cast (S.harInNeg R) (Fin.cast (S.harInNeg R).symm
              (Fin.castAdd (S.τ.arity R) j))).val
          else (base + S.q) + ((Fin.cast (S.harInNeg R) (Fin.cast (S.harInNeg R).symm
            (Fin.castAdd (S.τ.arity R) j))).val - S.q))).get
          (hsomeB (Fin.cast (S.harInNeg R).symm (Fin.castAdd (S.τ.arity R) j)))) =
          S.encNode m hm v := by
        funext j; simp only [hcastL j, Fin.val_castAdd, j.isLt, ↓reduceDIte]
        exact Option.some.inj ((Option.some_get _).trans
          ((updateBlock_apply_out _ _ _ (Or.inl (by omega))).trans (hs j)))
      have hyTup : (fun j : Fin (S.τ.arity R) => (updateBlock s (base + S.q) a
          (if _ : (Fin.cast (S.harInNeg R) (Fin.cast (S.harInNeg R).symm
            (Fin.natAdd S.q j))).val < S.q then
            base + (Fin.cast (S.harInNeg R) (Fin.cast (S.harInNeg R).symm
              (Fin.natAdd S.q j))).val
          else (base + S.q) + ((Fin.cast (S.harInNeg R) (Fin.cast (S.harInNeg R).symm
            (Fin.natAdd S.q j))).val - S.q))).get
          (hsomeB (Fin.cast (S.harInNeg R).symm (Fin.natAdd S.q j)))) = a := by
        funext j; have hnot : ¬ S.q + j.val < S.q := by omega
        have hsub : S.q + j.val - S.q = j.val := by omega
        simp only [hcastR j, Fin.val_natAdd, hnot, ↓reduceDIte, hsub]
        exact Option.some.inj ((Option.some_get _).trans (updateBlock_apply_in _ _ _ j))
      dsimp only
      rw [hxTup, S.decNode_encNode m hm]
      dsimp only
      rw [hkind, hyTup]
      change (if lit₀ = ⟨R, false, a⟩ then 1 else 0) * π ⟨R, false, a⟩ = _
      split_ifs <;> simp
    simp_rw [hpos, hneg]
    by_cases hR : lit₀.rel = R
    · simp only [hR, ↓reduceIte]
      generalize lit₀ = l at hR ⊢
      rcases l with ⟨R₀, pos₀, args₀⟩
      subst hR
      cases pos₀ with
      | true =>
        have h2 : ∑ a : Fin (S.τ.arity R₀) → Fin m,
            (if (⟨R₀, true, args₀⟩ : Literal S.τ (Fin m)) = ⟨R₀, false, a⟩
              then π ⟨R₀, false, a⟩ else 0) = 0 := Finset.sum_eq_zero fun a _ => by simp
        rw [h2, add_zero, Finset.sum_eq_single args₀]
        · simp
        · intro a _ hne; simp [hne.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      | false =>
        have h1 : ∑ a : Fin (S.τ.arity R₀) → Fin m,
            (if (⟨R₀, false, args₀⟩ : Literal S.τ (Fin m)) = ⟨R₀, true, a⟩
              then π ⟨R₀, true, a⟩ else 0) = 0 := Finset.sum_eq_zero fun a _ => by simp
        rw [h1, zero_add, Finset.sum_eq_single args₀]
        · simp
        · intro a _ hne; simp [hne.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · simp only [hR, ↓reduceIte]
      have h1 : ∑ a : Fin (S.τ.arity R) → Fin m,
          (if lit₀ = ⟨R, true, a⟩ then π ⟨R, true, a⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          have hne : lit₀ ≠ ⟨R, true, a⟩ := fun heq => hR (congrArg Literal.rel heq)
          simp only [hne, ↓reduceIte]
      have h2 : ∑ a : Fin (S.τ.arity R) → Fin m,
          (if lit₀ = ⟨R, false, a⟩ then π ⟨R, false, a⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          have hne : lit₀ ≠ ⟨R, false, a⟩ := fun heq => hR (congrArg Literal.rel heq)
          simp only [hne, ↓reduceIte]
      rw [h1, h2, add_zero]
  simp_rw [hterm]
  rw [Finset.sum_eq_single lit₀.rel]
  · simp
  · intro R _ hne; simp [hne.symm]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private theorem eval_phiLayer {m : ℕ} (hm : 2 ≤ m) (π : KInterp S.τ (Fin m) K) :
    ∀ (d base : ℕ) (s : ℕ → Option (Fin m)) (v : (S.T (encLength S.τ m)).Nodes),
      (S.T (encLength S.τ m)).nodeDepth v = d →
      (∀ j : Fin S.q, s (base + j.val) = some (S.encNode m hm v j)) →
      (S.phiLayer d base).evalOpt bo π S.rho s =
        ((S.T (encLength S.τ m)).nodeSubtree v).eval bo
          (fun i => (encodeInterpFin S.τ π)[i.1]'(by rw [encodeInterpFin_length]; exact i.isLt))
  | 0, base, s, v, hv, hs => S.eval_phi0 hm π base s v hv hs
  | d + 1, base, s, v, hv, hs => by
    classical
    let t := S.T (encLength S.τ m)
    let _ : Fintype t.Nodes := LayeredTree.instFintypeNodes t
    set xVec : Fin (encLength S.τ m) → K :=
      fun i => (encodeInterpFin S.τ π)[i.1]'(by rw [encodeInterpFin_length]; exact i.isLt)
    have ih := eval_phiLayer hm π d
    have hposD : 0 < t.nodeDepth v := by omega
    have hIndConst : (S.atomQ S.symIsConst S.harIsConst base).evalOpt bo π S.rho s =
        match t.nodeKind v with | .const _ => 1 | _ => 0 := by
      rw [S.eval_atomQ π S.symIsConst S.harIsConst base s (S.encNode m hm v) hs,
        S.rho_isConst m hm, S.decNode_encNode m hm]
    have hIndConstVal : (S.atomQ S.symConstVal S.harConstVal base).evalOpt bo π S.rho s =
        match t.nodeKind v with | .const c => c | _ => 0 := by
      rw [S.eval_atomQ π S.symConstVal S.harConstVal base s (S.encNode m hm v) hs,
        S.rho_constVal m hm, S.decNode_encNode m hm]
    have hIndAdd : (S.atomQ S.symIsAdd S.harIsAdd base).evalOpt bo π S.rho s =
        match t.nodeKind v with | .add => 1 | _ => 0 := by
      rw [S.eval_atomQ π S.symIsAdd S.harIsAdd base s (S.encNode m hm v) hs,
        S.rho_isAdd m hm, S.decNode_encNode m hm]
    have hIndMul : (S.atomQ S.symIsMul S.harIsMul base).evalOpt bo π S.rho s =
        match t.nodeKind v with | .mul => 1 | _ => 0 := by
      rw [S.eval_atomQ π S.symIsMul S.harIsMul base s (S.encNode m hm v) hs,
        S.rho_isMul m hm, S.decNode_encNode m hm]
    have hIndRel (op : RelOp) :
        (S.atomQ (S.symIsRel op) (S.harIsRel op) base).evalOpt bo π S.rho s =
          if t.nodeKind v = .rel op then 1 else 0 := by
      rw [S.eval_atomQ π (S.symIsRel op) (S.harIsRel op) base s (S.encNode m hm v) hs,
        S.rho_isRel op m hm, S.decNode_encNode m hm]
    have hs_upd_old (a : Fin S.q → Fin m) (j : Fin S.q) :
        updateBlock s (base + S.q) a (base + j.val) = some (S.encNode m hm v j) := by
      rw [updateBlock_apply_out _ _ _ (Or.inl (by have := j.isLt; omega)), hs j]
    have hs_upd_new (a : Fin S.q → Fin m) (j : Fin S.q) :
        updateBlock s (base + S.q) a ((base + S.q) + j.val) = some (a j) :=
      updateBlock_apply_in s (base + S.q) a j
    have eval_edge (pos : Bool) (a : Fin S.q → Fin m) :
        (S.atomQQ S.symEdge S.harEdge pos (base + S.q) base).evalOpt bo π S.rho
          (updateBlock s (base + S.q) a) =
        let isE : Prop := match S.decNode m hm a with | some u => t.isChild u v | none => False
        if pos then (if isE then 1 else 0) else (if isE then 0 else 1) := by
      rw [S.eval_atomQQ π S.symEdge S.harEdge pos (base + S.q) base _ a (S.encNode m hm v)
        (hs_upd_new a) (hs_upd_old a), S.rho_edge m hm]
      have hy : (fun j : Fin S.q => _) = a := funext fun j =>
        S.split_left a (S.encNode m hm v) S.harEdge j
      have hx : (fun j : Fin S.q => _) = S.encNode m hm v := funext fun j =>
        S.split_right a (S.encNode m hm v) S.harEdge j
      dsimp only
      rw [hy, hx, S.decNode_encNode m hm]
      cases S.decNode m hm a <;> rfl
    have eval_left (a : Fin S.q → Fin m) :
        (S.atomQQ S.symLeft S.harLeft true (base + S.q) base).evalOpt bo π S.rho
          (updateBlock s (base + S.q) a) =
        match S.decNode m hm a with
        | some u => if t.isLeftChild u v then 1 else 0
        | none => 0 := by
      rw [S.eval_atomQQ π S.symLeft S.harLeft true (base + S.q) base _ a (S.encNode m hm v)
        (hs_upd_new a) (hs_upd_old a), S.rho_left m hm]
      have hy : (fun j : Fin S.q => _) = a := funext fun j =>
        S.split_left a (S.encNode m hm v) S.harLeft j
      have hx : (fun j : Fin S.q => _) = S.encNode m hm v := funext fun j =>
        S.split_right a (S.encNode m hm v) S.harLeft j
      dsimp only
      rw [hy, hx, S.decNode_encNode m hm]
      cases S.decNode m hm a <;> rfl
    have eval_right (a : Fin S.q → Fin m) :
        (S.atomQQ S.symRight S.harRight true (base + S.q) base).evalOpt bo π S.rho
          (updateBlock s (base + S.q) a) =
        match S.decNode m hm a with
        | some u => if t.isRightChild u v then 1 else 0
        | none => 0 := by
      rw [S.eval_atomQQ π S.symRight S.harRight true (base + S.q) base _ a (S.encNode m hm v)
        (hs_upd_new a) (hs_upd_old a), S.rho_right m hm]
      have hy : (fun j : Fin S.q => _) = a := funext fun j =>
        S.split_left a (S.encNode m hm v) S.harRight j
      have hx : (fun j : Fin S.q => _) = S.encNode m hm v := funext fun j =>
        S.split_right a (S.encNode m hm v) S.harRight j
      dsimp only
      rw [hy, hx, S.decNode_encNode m hm]
      cases S.decNode m hm a <;> rfl
    have hrelTerm_zero (op : RelOp) (hne : t.nodeKind v ≠ .rel op) :
        (if hop : op ∈ S.O then
          FOExtFormula.and (S.atomQ (S.symIsRel op) (S.harIsRel op) base)
            (.cmp op hop
              (FOExtFormula.existsBlock (base + S.q) S.q
                (.and (S.atomQQ S.symLeft S.harLeft true (base + S.q) base)
                  (S.phiLayer d (base + S.q))))
              (FOExtFormula.existsBlock (base + S.q) S.q
                (.and (S.atomQQ S.symRight S.harRight true (base + S.q) base)
                  (S.phiLayer d (base + S.q)))))
        else S.zeroAtom).evalOpt bo π S.rho s = 0 := by
      split_ifs with hop
      · simp only [FOExtFormula.evalOpt_and, hIndRel op, hne, ↓reduceIte, zero_mul]
      · exact S.eval_zeroAtom π s
    simp only [phiLayer, FOExtFormula.evalOpt_or, FOExtFormula.evalOpt_and]
    rcases t.nodeKind_mem_of_nodeDepth_pos v hposD with
      ⟨c0, hk⟩ | hk | hk | ⟨op, hop, hk⟩
    · rw [hIndConst, hIndConstVal, hIndAdd, hIndMul, hk]
      rw [hrelTerm_zero .eq (by simp [hk]), hrelTerm_zero .neq (by simp [hk]),
        hrelTerm_zero .le (by simp [hk]), hrelTerm_zero .nle (by simp [hk])]
      simp [t.eval_of_nodeKind_const bo v c0 xVec hk]
    · rw [hIndConst, hIndAdd, hIndMul, hk]
      rw [hrelTerm_zero .eq (by simp [hk]), hrelTerm_zero .neq (by simp [hk]),
        hrelTerm_zero .le (by simp [hk]), hrelTerm_zero .nle (by simp [hk])]
      simp only [zero_mul, zero_add, add_zero, one_mul, evalOpt_existsBlock,
        FOExtFormula.evalOpt_and]
      have hsummand (a : Fin S.q → Fin m) :
          (S.atomQQ S.symEdge S.harEdge true (base + S.q) base).evalOpt bo π S.rho
            (updateBlock s (base + S.q) a) *
            (S.phiLayer d (base + S.q)).evalOpt bo π S.rho (updateBlock s (base + S.q) a) =
          if h : ∃ u : t.Nodes, S.encNode m hm u = a then
            if t.isChild h.choose v then (t.nodeSubtree h.choose).eval bo xVec else 0
          else 0 := by
        rw [eval_edge true a]
        by_cases hex : ∃ u : t.Nodes, S.encNode m hm u = a
        · simp only [hex, ↓reduceDIte]
          rw [S.decNode_some m hm a hex]
          simp only [↓reduceIte]
          by_cases hch : t.isChild hex.choose v
          · simp only [hch, ↓reduceIte, one_mul]
            have hdu : t.nodeDepth hex.choose = d := by
              have := t.nodeDepth_of_isChild hch; omega
            exact ih (base + S.q) _ hex.choose hdu fun j => by
              rw [hs_upd_new a j, hex.choose_spec]
          · simp only [hch, ↓reduceIte, zero_mul]
        · simp only [hex, ↓reduceDIte, S.decNode_none m hm a hex, ↓reduceIte, zero_mul]
      simp_rw [hsummand]
      rw [sum_embedding_indicator (S.encNode m hm)
        (fun u => if t.isChild u v then (t.nodeSubtree u).eval bo xVec else 0)]
      exact t.sum_isChild_eq bo v (fun u => (t.nodeSubtree u).eval bo xVec) hk xVec
        fun _ _ => rfl
    · rw [hIndConst, hIndAdd, hIndMul, hk]
      rw [hrelTerm_zero .eq (by simp [hk]), hrelTerm_zero .neq (by simp [hk]),
        hrelTerm_zero .le (by simp [hk]), hrelTerm_zero .nle (by simp [hk])]
      simp only [zero_mul, zero_add, add_zero, one_mul, evalOpt_forallBlock,
        FOExtFormula.evalOpt_or, FOExtFormula.evalOpt_and]
      have hfactor (a : Fin S.q → Fin m) :
          (S.atomQQ S.symEdge S.harEdge false (base + S.q) base).evalOpt bo π S.rho
            (updateBlock s (base + S.q) a) +
            (S.atomQQ S.symEdge S.harEdge true (base + S.q) base).evalOpt bo π S.rho
              (updateBlock s (base + S.q) a) *
            (S.phiLayer d (base + S.q)).evalOpt bo π S.rho (updateBlock s (base + S.q) a) =
          if h : ∃ u : t.Nodes, S.encNode m hm u = a then
            if t.isChild h.choose v then (t.nodeSubtree h.choose).eval bo xVec else 1
          else 1 := by
        rw [eval_edge false a, eval_edge true a]
        by_cases hex : ∃ u : t.Nodes, S.encNode m hm u = a
        · simp only [hex, ↓reduceDIte]
          rw [S.decNode_some m hm a hex]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hch : t.isChild hex.choose v
          · simp only [hch, ↓reduceIte, zero_add, one_mul]
            have hdu : t.nodeDepth hex.choose = d := by
              have := t.nodeDepth_of_isChild hch; omega
            exact ih (base + S.q) _ hex.choose hdu fun j => by
              rw [hs_upd_new a j, hex.choose_spec]
          · simp only [hch, ↓reduceIte, zero_mul, add_zero]
        · simp only [hex, ↓reduceDIte, S.decNode_none m hm a hex, Bool.false_eq_true,
            ↓reduceIte, zero_mul, add_zero]
      simp_rw [hfactor]
      rw [prod_embedding_indicator (S.encNode m hm)
        (fun u => if t.isChild u v then (t.nodeSubtree u).eval bo xVec else 1)]
      exact t.prod_isChild_eq bo v (fun u => (t.nodeSubtree u).eval bo xVec) hk xVec
        fun _ _ => rfl
    · rw [hIndConst, hIndAdd, hIndMul, hk]
      simp only [zero_mul, zero_add]
      have hactive :
          (if hop' : op ∈ S.O then
            FOExtFormula.and (S.atomQ (S.symIsRel op) (S.harIsRel op) base)
              (.cmp op hop'
                (FOExtFormula.existsBlock (base + S.q) S.q
                  (.and (S.atomQQ S.symLeft S.harLeft true (base + S.q) base)
                    (S.phiLayer d (base + S.q))))
                (FOExtFormula.existsBlock (base + S.q) S.q
                  (.and (S.atomQQ S.symRight S.harRight true (base + S.q) base)
                    (S.phiLayer d (base + S.q)))))
          else S.zeroAtom).evalOpt bo π S.rho s = (t.nodeSubtree v).eval bo xVec := by
        simp only [hop, ↓reduceDIte, FOExtFormula.evalOpt_and, FOExtFormula.evalOpt_cmp,
          hIndRel op, hk, ↓reduceIte, one_mul, evalOpt_existsBlock]
        have hLsum : (∑ a : Fin S.q → Fin m,
            (S.atomQQ S.symLeft S.harLeft true (base + S.q) base).evalOpt bo π S.rho
              (updateBlock s (base + S.q) a) *
            (S.phiLayer d (base + S.q)).evalOpt bo π S.rho (updateBlock s (base + S.q) a)) =
            ∑ u : t.Nodes,
              if t.isLeftChild u v then (t.nodeSubtree u).eval bo xVec else 0 := by
          have htermL (a : Fin S.q → Fin m) :
              (S.atomQQ S.symLeft S.harLeft true (base + S.q) base).evalOpt bo π S.rho
                (updateBlock s (base + S.q) a) *
              (S.phiLayer d (base + S.q)).evalOpt bo π S.rho (updateBlock s (base + S.q) a) =
              if h : ∃ u : t.Nodes, S.encNode m hm u = a then
                if t.isLeftChild h.choose v then (t.nodeSubtree h.choose).eval bo xVec else 0
              else 0 := by
            rw [eval_left a]
            by_cases hex : ∃ u : t.Nodes, S.encNode m hm u = a
            · simp only [hex, ↓reduceDIte]
              rw [S.decNode_some m hm a hex]
              by_cases hch : t.isLeftChild hex.choose v
              · simp only [hch, ↓reduceIte, one_mul]
                have hdu : t.nodeDepth hex.choose = d := by
                  have := t.nodeDepth_of_isLeftChild hch; omega
                exact ih (base + S.q) _ hex.choose hdu fun j => by
                  rw [hs_upd_new a j, hex.choose_spec]
              · simp only [hch, ↓reduceIte, zero_mul]
            · simp only [hex, ↓reduceDIte, S.decNode_none m hm a hex, zero_mul]
          simp_rw [htermL]
          exact sum_embedding_indicator (S.encNode m hm)
            (fun u => if t.isLeftChild u v then (t.nodeSubtree u).eval bo xVec else 0)
        have hRsum : (∑ a : Fin S.q → Fin m,
            (S.atomQQ S.symRight S.harRight true (base + S.q) base).evalOpt bo π S.rho
              (updateBlock s (base + S.q) a) *
            (S.phiLayer d (base + S.q)).evalOpt bo π S.rho (updateBlock s (base + S.q) a)) =
            ∑ u : t.Nodes,
              if t.isRightChild u v then (t.nodeSubtree u).eval bo xVec else 0 := by
          have htermR (a : Fin S.q → Fin m) :
              (S.atomQQ S.symRight S.harRight true (base + S.q) base).evalOpt bo π S.rho
                (updateBlock s (base + S.q) a) *
              (S.phiLayer d (base + S.q)).evalOpt bo π S.rho (updateBlock s (base + S.q) a) =
              if h : ∃ u : t.Nodes, S.encNode m hm u = a then
                if t.isRightChild h.choose v then (t.nodeSubtree h.choose).eval bo xVec else 0
              else 0 := by
            rw [eval_right a]
            by_cases hex : ∃ u : t.Nodes, S.encNode m hm u = a
            · simp only [hex, ↓reduceDIte]
              rw [S.decNode_some m hm a hex]
              by_cases hch : t.isRightChild hex.choose v
              · simp only [hch, ↓reduceIte, one_mul]
                have hdu : t.nodeDepth hex.choose = d := by
                  have := t.nodeDepth_of_isRightChild hch; omega
                exact ih (base + S.q) _ hex.choose hdu fun j => by
                  rw [hs_upd_new a j, hex.choose_spec]
              · simp only [hch, ↓reduceIte, zero_mul]
            · simp only [hex, ↓reduceDIte, S.decNode_none m hm a hex, zero_mul]
          simp_rw [htermR]
          exact sum_embedding_indicator (S.encNode m hm)
            (fun u => if t.isRightChild u v then (t.nodeSubtree u).eval bo xVec else 0)
        rw [hLsum, hRsum]
        exact t.rel_eval_via_children bo v op (fun u => (t.nodeSubtree u).eval bo xVec)
          hk xVec (fun _ _ => rfl) (fun _ _ => rfl)
      cases op with
      | eq =>
        rw [hactive, hrelTerm_zero .neq (by simp [hk]), hrelTerm_zero .le (by simp [hk]),
          hrelTerm_zero .nle (by simp [hk])]
        simp
      | neq =>
        rw [hactive, hrelTerm_zero .eq (by simp [hk]), hrelTerm_zero .le (by simp [hk]),
          hrelTerm_zero .nle (by simp [hk])]
        simp
      | le =>
        rw [hactive, hrelTerm_zero .eq (by simp [hk]), hrelTerm_zero .neq (by simp [hk]),
          hrelTerm_zero .nle (by simp [hk])]
        simp
      | nle =>
        rw [hactive, hrelTerm_zero .eq (by simp [hk]), hrelTerm_zero .neq (by simp [hk]),
          hrelTerm_zero .le (by simp [hk])]
        simp

private theorem eval_sentence (m : ℕ) (π : KInterp S.τ (Fin m) K) :
    S.f (encodeInterpFin S.τ π) = S.sentence.evalSentence bo π S.rho := by
  classical
  have hf_eq_T : S.f (encodeInterpFin S.τ π) =
      (S.T (encLength S.τ m)).eval bo (fun i => (encodeInterpFin S.τ π)[i.1]'(by
        rw [encodeInterpFin_length]; exact i.isLt)) := by
    have h1 := S.hevalT (encodeInterpFin S.τ π)
    have hlen : (encodeInterpFin S.τ π).length = encLength S.τ m := encodeInterpFin_length S.τ π
    have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : Fin n₁ → K),
        (S.T n₁).eval bo x = (S.T n₂).eval bo (fun i => x (i.cast h.symm)) := by
      rintro n _ rfl x; rfl
    rw [h1, hcast hlen]
    rfl
  rw [FOExtFormula.evalSentence_eq]
  simp only [sentence, FOExtFormula.evalOpt_or, FOExtFormula.evalOpt_and,
    S.eval_nullary π (fun _ => none) S.symIsZero S.harIsZero,
    S.eval_nullary π (fun _ => none) S.symOutZero S.harOutZero,
    S.eval_nullary π (fun _ => none) S.symIsOne S.harIsOne,
    S.eval_nullary π (fun _ => none) S.symIsGe2 S.harIsGe2]
  by_cases hm0 : m = 0
  · subst hm0
    have hlen0 : (encodeInterpFin S.τ π).length = 0 := by
      rw [encodeInterpFin_length, encLength_eq_sum]
      exact Finset.sum_eq_zero fun R _ => by
        have : max (S.τ.arity R) 1 ≠ 0 := by omega
        simp [Nat.zero_pow (Nat.pos_of_ne_zero this)]
    have hnil : encodeInterpFin S.τ π = [] := List.eq_nil_of_length_eq_zero hlen0
    rw [hnil, S.rho_isZero, S.rho_isOne, S.rho_isGe2, S.rho_outZero]
    simp
  · by_cases hm1 : m = 1
    · subst hm1
      rw [S.rho_isZero, S.rho_isOne, S.rho_isGe2]
      simp only [show (1 : ℕ) ≠ 0 by decide, show ¬ (2 ≤ 1) by decide, ↓reduceIte,
        zero_mul, zero_add, one_mul, add_zero]
      rw [hf_eq_T]
      refine (evalOpt_treeOnFinOneToSentence bo S.symZero S.symOne S.harZero S.harOne π S.rho
        (fun _ => none) (fun a => S.rho_zero 1 a) (fun a => S.rho_one 1 a)
        (S.T (encLength S.τ 1)) (fun u => S.symConstOne (S.e1 u))
        (fun u => S.harConstOne (S.e1 u)) ?_).symm
      intro u c a hu
      rw [S.rho_constOne u a, hu]
    · have hm : 2 ≤ m := by omega
      rw [S.rho_isZero, S.rho_isOne, S.rho_isGe2]
      simp only [hm0, hm1, hm, ↓reduceIte, zero_mul, add_zero, zero_add, one_mul]
      rw [hf_eq_T]
      let t := S.T (encLength S.τ m)
      set xVec : Fin (encLength S.τ m) → K :=
        fun i => (encodeInterpFin S.τ π)[i.1]'(by rw [encodeInterpFin_length]; exact i.isLt)
      simp only [phiGe2, evalOpt_existsBlock, FOExtFormula.evalOpt_and]
      have hroot_term (a : Fin S.q → Fin m) :
          (S.atomQ S.symIsRoot S.harIsRoot 0).evalOpt bo π S.rho (updateBlock (fun _ => none) 0 a) *
            (S.phiLayer S.D 0).evalOpt bo π S.rho (updateBlock (fun _ => none) 0 a) =
          if a = S.encNode m hm t.rootNode then t.eval bo xVec else 0 := by
        have hs0 (j : Fin S.q) : updateBlock (fun _ => none) 0 a (0 + j.val) = some (a j) :=
          updateBlock_apply_in (fun _ => none) 0 a j
        rw [S.eval_atomQ π S.symIsRoot S.harIsRoot 0 _ a hs0, S.rho_isRoot m hm]
        by_cases ha : a = S.encNode m hm t.rootNode
        · subst ha; rw [S.decNode_encNode m hm]; dsimp only [t]; simp only [↓reduceIte, one_mul]
          rw [S.eval_phiLayer hm π S.D 0 _ t.rootNode t.nodeDepth_rootNode hs0]
          exact t.eval_nodeSubtree_rootNode bo xVec
        · simp only [ha, ↓reduceIte]
          by_cases hex : ∃ u : t.Nodes, S.encNode m hm u = a
          · rw [S.decNode_some m hm a hex]
            have hne : hex.choose ≠ t.rootNode := fun heq =>
              ha (hex.choose_spec.symm.trans (congrArg _ heq))
            dsimp only [t] at hne ⊢; simp only [hne, ↓reduceIte, zero_mul]
          · rw [S.decNode_none m hm a hex, zero_mul]
      simp_rw [hroot_term]
      rw [Finset.sum_eq_single (S.encNode m hm t.rootNode)]
      · simp [t]
      · intro a _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

end DirTwoSpec

public section

/-- **Direction 2 of Theorem `thm:fo_aco` (`main.tex:1795-1863`)**: every function `f ∈ FAC⁰_K[O]`
is definable on encoded `K`-interpretations (over any nonempty finite relational vocabulary `τ`)
by a single `FO(O, Arb_K)` sentence `φ` with built-in interpretation `ρ` in `Arb_K`. -/
theorem fac0_subset_fo_arb {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} (_hne : 0 < τ.numRels) {O : Set RelOp}
    {f : List K → K} (hf : InFAC0With K bo O f) :
    InFOKOnVocab K bo τ O Set.univ f := by
  obtain ⟨D, T, hpolyT, hevalT, _, _⟩ := exists_layeredTree_family_of_mem_FAC0With bo O hf
  have hpolyEnc : Cslib.PolynomiallyBounded (encLength τ) := by
    let M : ℕ := Finset.univ.sup fun R : Fin τ.numRels => max (τ.arity R) 1
    have hsum (m : ℕ) : encLength τ m ≤ τ.numRels * ((m + 1) ^ M * 2) := by
      rw [encLength_eq_sum]
      calc ∑ R : Fin τ.numRels, m ^ max (τ.arity R) 1 * 2
        _ ≤ ∑ _R : Fin τ.numRels, (m + 1) ^ M * 2 := Finset.sum_le_sum fun R _ =>
            Nat.mul_le_mul_right 2 ((Nat.pow_le_pow_left (Nat.le_succ m) _).trans
              (Nat.pow_le_pow_right (by omega)
                (Finset.le_sup (f := fun R : Fin τ.numRels => max (τ.arity R) 1)
                  (Finset.mem_univ R))))
        _ = τ.numRels * ((m + 1) ^ M * 2) := by simp
    exact (by fun_prop : Cslib.PolynomiallyBounded (fun m => τ.numRels * ((m +
      1) ^ M * 2))).mono_of_le
      hsum
  obtain ⟨c, e, hce⟩ := Cslib.polynomiallyBounded_iff_le.mp (hpolyT.comp hpolyEnc)
  let S : DirTwoSpec K bo :=
    { τ := τ, O := O, f := f, D := D, q := c + 2 * e, T := T
      hnode_le := fun m hm => by
        have hc : c ≤ m ^ c := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hm c)
        have hme : (m + 1) ^ e ≤ m ^ (2 * e) := by
          calc (m + 1) ^ e ≤ (2 * m) ^ e := Nat.pow_le_pow_left (by omega) e
            _ = 2 ^ e * m ^ e := mul_pow 2 m e
            _ ≤ m ^ e * m ^ e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm e)
            _ = m ^ (2 * e) := by rw [← pow_add, two_mul]
        calc (T (encLength τ m)).nodeCount ≤ c * (m + 1) ^ e := hce m
          _ ≤ m ^ c * m ^ (2 * e) := Nat.mul_le_mul hc hme
          _ = m ^ (c + 2 * e) := (pow_add m c (2 * e)).symm
      hevalT := fun xs => (hevalT xs).symm }
  exact ⟨S.sigma, S.rho, S.sentence, S.rho.inFamily_univ, S.isSentence_sentence, S.eval_sentence⟩

end

end DirectionTwo

end Papers.arxiv_2502_12939
