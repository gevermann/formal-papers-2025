module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Classification of
   states on certain orthomodular structures", arXiv:2503.00006,
   https://arxiv.org/abs/2503.00006. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_00006/README.md.
-/

public import Papers.arxiv_2503_00006.States

/-!
# Classification of States on Implicative-Orthomodular Lattices

This module formalizes Section 5 of Lavinia Corina Ciungu's preprint
*Classification of states on certain orthomodular structures* (`arXiv:2503.00006v1`), introducing
unital, full, and rich sets of states on implicative involutive BE algebras, establishing their
basic properties, refuting unital Jauch-Piron richness on general implicative involutive BE
algebras while proving its sharp repair on implicative-orthomodular lattices, proving the
classification theorems characterizing implicative-orthomodular lattices and implicative-Boolean
algebras via rich or full sets of states / `(P)`-states / valuations, and providing concrete
intended-domain witnesses on `Bool`, `ModularM (Fin 2 ⊕ Fin 2)`, and closed subspaces of Hilbert
spaces `ClosedSubmodule 𝕜 E`.

## Main declarations

- `Papers.arxiv_2503_00006.IsUnital`, `Papers.arxiv_2503_00006.IsFull`,
  `Papers.arxiv_2503_00006.IsRich`: unital, full, and rich sets of states on an implicative
  involutive BE algebra.
- `Papers.arxiv_2503_00006.IsRich.isUnital`, `Papers.arxiv_2503_00006.IsRich.isFull`,
  `Papers.arxiv_2503_00006.IsFull.leL_of_forall_le`,
  `Papers.arxiv_2503_00006.IsFull.eq_of_forall_eq`: structural properties of rich and full sets
  of states.
- `Papers.arxiv_2503_00006.exists_unital_jauchPiron_not_rich`: counterexample on
  `SixElemNonIOML` showing that a unital set of Jauch-Piron states on a general implicative
  involutive BE algebra need not be rich.
- `Papers.arxiv_2503_00006.IsUnital.isRich_of_ioml`: repaired richness theorem showing that on
  any implicative-orthomodular lattice, a unital set of Jauch-Piron states is rich.
- `Papers.arxiv_2503_00006.ioml_of_exists_rich_states`,
  `Papers.arxiv_2503_00006.iba_of_exists_rich_pStates`,
  `Papers.arxiv_2503_00006.ioml_of_exists_full_states`,
  `Papers.arxiv_2503_00006.iba_of_exists_full_valuations`: classification theorems
  characterizing implicative-orthomodular lattices and implicative-Boolean algebras via rich or
  full families of states.
- `Papers.arxiv_2503_00006.ClosedSubmodule.vectorState`,
  `Papers.arxiv_2503_00006.ClosedSubmodule.vectorStates`,
  `Papers.arxiv_2503_00006.ClosedSubmodule.isRich_vectorStates`,
  `Papers.arxiv_2503_00006.ClosedSubmodule.isJauchPiron_vectorState`,
  `Papers.arxiv_2503_00006.State.isRich_boolSingleton`,
  `Papers.arxiv_2503_00006.State.not_isFull_mo2HalfSingleton`,
  `Papers.arxiv_2503_00006.State.isRich_mo2RichStates`: non-vacuity witnesses on Boolean,
  finite non-Boolean (`ModularM (Fin 2 ⊕ Fin 2)`), and infinite Hilbert-space
  (`ClosedSubmodule 𝕜 E`) models.

## Source correspondence

- Definition 5.1: `IsUnital`, `IsFull`, `IsRich` (with `_def` / `_iff` lemmas).
- Remarks 5.2: `IsRich.isUnital`, `IsRich.isFull`, `IsFull.leL_of_forall_le`,
  `IsFull.eq_of_forall_eq`.
- Proposition 5.3: refuted on general implicative involutive BE algebras by
  `exists_unital_jauchPiron_not_rich` (`SixElemNonIOML`); repaired on IOMLs by
  `IsUnital.isRich_of_ioml` (see `README.md` under `## Formalization Notes`).
- Proposition 5.4: `ioml_of_exists_rich_states`, `iba_of_exists_rich_pStates`,
  `nonempty_implicativeBooleanAlgebra_of_exists_rich_pStates`.
- Proposition 5.5: `ioml_of_exists_full_states`, `iba_of_exists_full_valuations`,
  `nonempty_implicativeBooleanAlgebra_of_exists_full_valuations`.
-/

public section

namespace Papers.arxiv_2503_00006

open BEAlgebra BoundedBEAlgebra _root_.InvolutiveBEAlgebra QuantumWajsbergAlgebra
open ImplicativeInvolutiveBEAlgebra ImplicativeOrthomodularLattice

section StateSetDefs

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

/-- A set $S \subseteq \mathcal{S}(X)$ is *unital* if for every nonzero $x \in X$ there exists
$s \in S$ such that $s(x) = 1$. -/
def IsUnital (S : Set (State X)) : Prop :=
  ∀ x : X, x ≠ 0 → ∃ s ∈ S, s x = 1

/-- Definitional unfolding of `IsUnital`. -/
lemma isUnital_def (S : Set (State X)) :
    IsUnital S = (∀ x : X, x ≠ 0 → ∃ s ∈ S, s x = 1) := by
  rfl

/-- Characterization of `IsUnital`. -/
lemma isUnital_iff (S : Set (State X)) :
    IsUnital S ↔ ∀ x : X, x ≠ 0 → ∃ s ∈ S, s x = 1 := by
  exact Iff.rfl

/-- A set $S \subseteq \mathcal{S}(X)$ is *full* if for all $x, y \in X$ with $x \nleqslant_L y$,
there exists $s \in S$ such that $s(x) \nleq s(y)$. -/
def IsFull (S : Set (State X)) : Prop :=
  ∀ x y : X, ¬ leL x y → ∃ s ∈ S, ¬ (s x ≤ s y)

/-- Definitional unfolding of `IsFull`. -/
lemma isFull_def (S : Set (State X)) :
    IsFull S = (∀ x y : X, ¬ leL x y → ∃ s ∈ S, ¬ (s x ≤ s y)) := by
  rfl

/-- Characterization of `IsFull`. -/
lemma isFull_iff (S : Set (State X)) :
    IsFull S ↔ ∀ x y : X, ¬ leL x y → ∃ s ∈ S, ¬ (s x ≤ s y) := by
  exact Iff.rfl

/-- A set $S \subseteq \mathcal{S}(X)$ is *rich* if for all $x, y \in X$ with $x \nleqslant_L y$,
there exists $s \in S$ such that $s(x) = 1$ and $s(y) \neq 1$. -/
def IsRich (S : Set (State X)) : Prop :=
  ∀ x y : X, ¬ leL x y → ∃ s ∈ S, s x = 1 ∧ s y ≠ 1

/-- Definitional unfolding of `IsRich`. -/
lemma isRich_def (S : Set (State X)) :
    IsRich S = (∀ x y : X, ¬ leL x y → ∃ s ∈ S, s x = 1 ∧ s y ≠ 1) := by
  rfl

/-- Characterization of `IsRich`. -/
lemma isRich_iff (S : Set (State X)) :
    IsRich S ↔ ∀ x y : X, ¬ leL x y → ∃ s ∈ S, s x = 1 ∧ s y ≠ 1 := by
  exact Iff.rfl

/-- Every rich set of states is unital. -/
theorem IsRich.isUnital {S : Set (State X)} (h : IsRich S) : IsUnital S := by
  intro x hx0
  have hnle : ¬ leL x 0 := by
    intro hle
    rw [leL_iff, bCompl_zero, imp_one, bCompl_one] at hle
    exact hx0 hle
  rcases h x 0 hnle with ⟨s, hs, hsx, _⟩
  exact ⟨s, hs, hsx⟩

/-- Every rich set of states is full. -/
theorem IsRich.isFull {S : Set (State X)} (h : IsRich S) : IsFull S := by
  intro x y hnle
  rcases h x y hnle with ⟨s, hs, hsx, hsy⟩
  refine ⟨s, hs, fun hle ↦ hsy ?_⟩
  have hle1 : s y ≤ 1 := s.le_one y
  linarith

/-- If $S$ is full and $s(x) \le s(y)$ for all $s \in S$, then $x \le_L y$. -/
theorem IsFull.leL_of_forall_le {S : Set (State X)} (h : IsFull S) {x y : X}
    (hle : ∀ s ∈ S, s x ≤ s y) : leL x y := by
  by_contra hnle
  rcases h x y hnle with ⟨s, hs, hnsle⟩
  exact hnsle (hle s hs)

/-- If $S$ is full and $s(x) = s(y)$ for all $s \in S$, then $x = y$. -/
theorem IsFull.eq_of_forall_eq {S : Set (State X)} (h : IsFull S) {x y : X}
    (heq : ∀ s ∈ S, s x = s y) : x = y :=
  leL_antisymm
    (h.leL_of_forall_le fun s hs ↦ le_of_eq (heq s hs))
    (h.leL_of_forall_le fun s hs ↦ le_of_eq (heq s hs).symm)

end StateSetDefs

section RichUnitalCounterexample

private def sixCode1 : SixElemNonIOML → ℤ
  | .e0 => 0
  | .e1 => 0
  | .e2 => 1
  | .e3 => 1
  | .e4 => 0
  | .e5 => 1

private def sixCode2 : SixElemNonIOML → ℤ
  | .e0 => 0
  | .e1 => 1
  | .e2 => 0
  | .e3 => 0
  | .e4 => 1
  | .e5 => 1

private lemma sixCode1_mem_Icc (x : SixElemNonIOML) :
    (sixCode1 x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  cases x <;> simp only [sixCode1] <;> constructor <;> norm_num

private lemma sixCode2_mem_Icc (x : SixElemNonIOML) :
    (sixCode2 x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  cases x <;> simp only [sixCode2] <;> constructor <;> norm_num

private lemma sixCode1_imp_of_leL (x y : SixElemNonIOML) (h : leL y x) :
    sixCode1 (imp x y) = sixCode1 (bCompl x) + sixCode1 y := by
  rw [leL_iff, SixElemNonIOML.bCompl_eq, SixElemNonIOML.imp_eq,
    SixElemNonIOML.bCompl_eq] at h
  simp only [SixElemNonIOML.imp_eq, SixElemNonIOML.bCompl_eq]
  revert x y h
  decide

private lemma sixCode2_imp_of_leL (x y : SixElemNonIOML) (h : leL y x) :
    sixCode2 (imp x y) = sixCode2 (bCompl x) + sixCode2 y := by
  rw [leL_iff, SixElemNonIOML.bCompl_eq, SixElemNonIOML.imp_eq,
    SixElemNonIOML.bCompl_eq] at h
  simp only [SixElemNonIOML.imp_eq, SixElemNonIOML.bCompl_eq]
  revert x y h
  decide

private def sixState1 : State SixElemNonIOML where
  toFun x := (sixCode1 x : ℝ)
  mem_Icc' := sixCode1_mem_Icc
  map_one' := by
    change ((sixCode1 .e5 : ℤ) : ℝ) = 1
    simp [sixCode1]
  map_imp_of_leL' x y h := by
    have hz := congrArg (Int.cast (R := ℝ)) (sixCode1_imp_of_leL x y h)
    push_cast at hz
    exact hz

private def sixState2 : State SixElemNonIOML where
  toFun x := (sixCode2 x : ℝ)
  mem_Icc' := sixCode2_mem_Icc
  map_one' := by
    change ((sixCode2 .e5 : ℤ) : ℝ) = 1
    simp [sixCode2]
  map_imp_of_leL' x y h := by
    have hz := congrArg (Int.cast (R := ℝ)) (sixCode2_imp_of_leL x y h)
    push_cast at hz
    exact hz

@[simp]
private lemma sixState1_apply (x : SixElemNonIOML) :
    sixState1 x = (sixCode1 x : ℝ) :=
  rfl

@[simp]
private lemma sixState2_apply (x : SixElemNonIOML) :
    sixState2 x = (sixCode2 x : ℝ) :=
  rfl

private lemma sixCode1_jauchPiron (x y : SixElemNonIOML) :
    sixCode1 x = 1 → sixCode1 y = 0 → sixCode1 (x.impTable y) = 0 := by
  revert x y
  decide

private lemma sixCode2_jauchPiron (x y : SixElemNonIOML) :
    sixCode2 x = 1 → sixCode2 y = 0 → sixCode2 (x.impTable y) = 0 := by
  revert x y
  decide

private lemma isJauchPiron_sixState1 : IsJauchPiron sixState1 := by
  intro x y hx hy
  simp only [sixState1_apply] at hx hy ⊢
  have hx' : sixCode1 x = 1 := by exact_mod_cast hx
  have hy' : sixCode1 y = 0 := by exact_mod_cast hy
  have h0 := sixCode1_jauchPiron x y hx' hy'
  change (sixCode1 (x.impTable y) : ℝ) = 0
  rw [h0]
  norm_num

private lemma isJauchPiron_sixState2 : IsJauchPiron sixState2 := by
  intro x y hx hy
  simp only [sixState2_apply] at hx hy ⊢
  have hx' : sixCode2 x = 1 := by exact_mod_cast hx
  have hy' : sixCode2 y = 0 := by exact_mod_cast hy
  have h0 := sixCode2_jauchPiron x y hx' hy'
  change (sixCode2 (x.impTable y) : ℝ) = 0
  rw [h0]
  norm_num

private lemma isUnital_sixPair :
    IsUnital ({sixState1, sixState2} : Set (State SixElemNonIOML)) := by
  intro x hx0
  cases x
  · exact absurd rfl hx0
  · exact ⟨sixState2, by simp, by simp [sixCode2]⟩
  · exact ⟨sixState1, by simp, by simp [sixCode1]⟩
  · exact ⟨sixState1, by simp, by simp [sixCode1]⟩
  · exact ⟨sixState2, by simp, by simp [sixCode2]⟩
  · exact ⟨sixState1, by simp, by simp [sixCode1]⟩

private lemma not_isRich_sixPair :
    ¬ IsRich ({sixState1, sixState2} : Set (State SixElemNonIOML)) := by
  intro hrich
  have hnle : ¬ leL SixElemNonIOML.e2 SixElemNonIOML.e3 := by
    rw [leL_iff, SixElemNonIOML.bCompl_eq, SixElemNonIOML.imp_eq, SixElemNonIOML.bCompl_eq]
    decide
  rcases hrich .e2 .e3 hnle with ⟨s, hs, hs2, hs3⟩
  rcases hs with rfl | rfl
  · simp [sixCode1] at hs3
  · simp [sixCode2] at hs2

/-- Counterexample to unital Jauch-Piron richness on general implicative involutive BE algebras:
in `SixElemNonIOML`, `{sixState1, sixState2}` is a unital set of Jauch-Piron states that is not
rich. -/
theorem exists_unital_jauchPiron_not_rich :
    ∃ (X : Type) (_ : ImplicativeInvolutiveBEAlgebra X) (S : Set (State X)),
      IsUnital S ∧ (∀ s ∈ S, IsJauchPiron s) ∧ ¬ IsRich S := by
  refine ⟨SixElemNonIOML, SixElemNonIOML.instImplicativeInvolutiveBEAlgebra,
    {sixState1, sixState2}, isUnital_sixPair, ?_, not_isRich_sixPair⟩
  rintro s (rfl | rfl)
  · exact isJauchPiron_sixState1
  · exact isJauchPiron_sixState2

end RichUnitalCounterexample

section RepairedRichnessAndClassification

/-- On an implicative-orthomodular lattice, every unital set of Jauch-Piron states is rich. -/
theorem IsUnital.isRich_of_ioml {X : Type*} [ImplicativeOrthomodularLattice X]
    {S : Set (State X)} (hun : IsUnital S) (hjp : ∀ s ∈ S, IsJauchPiron s) : IsRich S := by
  intro x y hnle
  set z : X := bCompl (imp x (bCompl y))
  have hzx : leL z x := by
    have h := bCompl_leL_imp x (bCompl y)
    rwa [leL_iff_bCompl_leL_bCompl, bCompl_bCompl] at h
  have himp1 : imp x z ≠ 1 := by
    intro himp
    have hle : x ≤ z := (le_iff_imp_eq_one x z).2 himp
    have hzxQ : leQ z x := leQ_of_leL hzx
    have hzx_eq : z = x := eq_of_leQ_of_ge hzxQ hle
    exact hnle ((leL_iff x y).2 hzx_eq.symm)
  have hne0 : bCompl (imp x z) ≠ 0 := by
    intro h0
    apply himp1
    have h := congrArg bCompl h0
    rwa [bCompl_bCompl, bCompl_zero] at h
  rcases hun (bCompl (imp x z)) hne0 with ⟨s, hs, hs1⟩
  have hsimpxz : s (imp x z) = 0 := by
    rw [s.map_bCompl] at hs1
    linarith
  have hsum : s (bCompl x) + s z = 0 := by
    rw [← s.map_imp_of_leL hzx]
    exact hsimpxz
  have hsbx : s (bCompl x) = 0 := by
    have h1 := s.nonneg (bCompl x)
    have h2 := s.nonneg z
    linarith
  have hsz : s z = 0 := by
    have h1 := s.nonneg (bCompl x)
    have h2 := s.nonneg z
    linarith
  have hsx : s x = 1 := by
    rw [s.map_bCompl] at hsbx
    linarith
  have hsimp_xy : s (imp x (bCompl y)) = 1 := by
    have h := hsz
    dsimp only [z] at h
    rw [s.map_bCompl] at h
    linarith
  refine ⟨s, hs, hsx, fun hsy ↦ ?_⟩
  have hsby : s (bCompl y) = 0 := by
    rw [s.map_bCompl, hsy]
    norm_num
  have hzero : s (imp x (bCompl y)) = 0 := hjp s hs hsx hsby
  linarith

section ClassificationTheorems

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

/-- If an implicative involutive BE algebra possesses a rich set of states, then it is an
implicative-orthomodular lattice (`SatisfiesIOM X`). -/
theorem ioml_of_exists_rich_states (h : ∃ S : Set (State X), IsRich S) :
    SatisfiesIOM X := by
  rcases h with ⟨S, hS⟩
  refine ioml_iff_orderDeductiveSystem_P1_separation.2 (fun x y hnle ↦ ?_)
  rcases hS y x hnle with ⟨s, _, hsy, hsx⟩
  exact ⟨s.ker, s.ker_mem_orderDeductiveSystems, s.ker_satisfiesP1, hsy, hsx⟩

/-- If an implicative involutive BE algebra possesses a rich set of `(P)`-states, then it is an
implicative-Boolean algebra (`SatisfiesIOM X ∧ BEAlgebra.IsSupComm X`). -/
theorem iba_of_exists_rich_pStates
    (h : ∃ S : Set (State X), IsRich S ∧ ∀ s ∈ S, IsPState s) :
    SatisfiesIOM X ∧ BEAlgebra.IsSupComm X := by
  rcases h with ⟨S, hS, hp⟩
  refine iba_iff_orderDeductiveSystem_P2_separation.2 (fun x y hnle ↦ ?_)
  rcases hS y x hnle with ⟨s, hs, hsy, hsx⟩
  exact ⟨s.ker, s.ker_mem_orderDeductiveSystems, (hp s hs).ker_satisfiesP2, hsy, hsx⟩

/-- Existence of a rich set of `(P)`-states on an implicative involutive BE algebra yields an
`ImplicativeBooleanAlgebra X` instance. -/
theorem nonempty_implicativeBooleanAlgebra_of_exists_rich_pStates
    (h : ∃ S : Set (State X), IsRich S ∧ ∀ s ∈ S, IsPState s) :
    Nonempty (ImplicativeBooleanAlgebra X) :=
  let hIBA := iba_of_exists_rich_pStates h
  ⟨ImplicativeBooleanAlgebra.ofIOMAndIsSupComm hIBA.1 hIBA.2⟩

/-- If an implicative involutive BE algebra possesses a full set of states, then it is an
implicative-orthomodular lattice (`SatisfiesIOM X`). -/
theorem ioml_of_exists_full_states (h : ∃ S : Set (State X), IsFull S) :
    SatisfiesIOM X := by
  rcases h with ⟨S, hS⟩
  refine ((ioml_tfae_leL (X := X)).out 3 1).1 (fun x y hxy ↦ ?_)
  symm
  refine hS.eq_of_forall_eq (fun s _ ↦ ?_)
  rw [cup_def, s.map_imp_of_leL (leL_imp_right x y), s.map_bCompl, s.map_imp_of_leL hxy,
    s.map_bCompl]
  ring

/-- If an implicative involutive BE algebra possesses a full set of valuations, then it is an
implicative-Boolean algebra (`SatisfiesIOM X ∧ BEAlgebra.IsSupComm X`). -/
theorem iba_of_exists_full_valuations
    (h : ∃ S : Set (State X), IsFull S ∧ ∀ s ∈ S, IsValuation s) :
    SatisfiesIOM X ∧ BEAlgebra.IsSupComm X := by
  rcases h with ⟨S, hS, hval⟩
  have hIOM : SatisfiesIOM X := ioml_of_exists_full_states ⟨S, hS⟩
  let A : ImplicativeOrthomodularLattice X := ImplicativeOrthomodularLattice.ofIOM hIOM
  refine ⟨hIOM, (BEAlgebra.isSupComm_iff).2 (fun x y ↦ ?_)⟩
  refine hS.eq_of_forall_eq (fun s hs ↦ ?_)
  have h1 : imp (cup x y) (cup y x) = 1 :=
    @ImplicativeOrthomodularLattice.cup_imp_cup_comm_eq_one X A x y
  have h2 : imp (cup y x) (cup x y) = 1 :=
    @ImplicativeOrthomodularLattice.cup_imp_cup_comm_eq_one X A y x
  have hv := hval s hs (cup x y) (cup y x)
  rw [h1, h2, s.map_one] at hv
  linarith

/-- Existence of a full set of valuations on an implicative involutive BE algebra yields an
`ImplicativeBooleanAlgebra X` instance. -/
theorem nonempty_implicativeBooleanAlgebra_of_exists_full_valuations
    (h : ∃ S : Set (State X), IsFull S ∧ ∀ s ∈ S, IsValuation s) :
    Nonempty (ImplicativeBooleanAlgebra X) :=
  let hIBA := iba_of_exists_full_valuations h
  ⟨ImplicativeBooleanAlgebra.ofIOMAndIsSupComm hIBA.1 hIBA.2⟩

end ClassificationTheorems

end RepairedRichnessAndClassification

section ConcreteWitnesses

open scoped MO2IOML

namespace State

/-- The singleton `{boolState}` is a rich set of valuations on `Bool`. -/
theorem isRich_boolSingleton : IsRich ({boolState} : Set (State Bool)) := by
  intro x y hnle
  cases x <;> cases y
  · exact absurd (leL_refl false) hnle
  · have hle : leL false true := by
      rw [leL_iff, Bool.bCompl_eq, Bool.imp_eq, Bool.bCompl_eq]
      decide
    exact absurd hle hnle
  · exact ⟨boolState, rfl, rfl, by simp⟩
  · exact absurd (leL_refl true) hnle

/-- The singleton `{mo2HalfState}` is neither rich nor full on `ModularM (Fin 2 ⊕ Fin 2)`. -/
theorem not_isFull_mo2HalfSingleton :
    ¬ IsFull ({mo2HalfState} : Set (State (_root_.ModularM (Fin 2 ⊕ Fin 2)))) := by
  intro hfull
  have hnle : ¬ leL (_root_.ModularM.atom (Sum.inl (0 : Fin 2)) :
      _root_.ModularM (Fin 2 ⊕ Fin 2)) (.atom (Sum.inl 1)) := by
    rw [ComplOrthomodularLattice.toImplicativeOrthomodularLattice_leL, _root_.ModularM.le_def]
    decide
  rcases hfull (.atom (Sum.inl 0)) (.atom (Sum.inl 1)) hnle with ⟨s, hs, hnsle⟩
  rcases hs with rfl
  apply hnsle
  simp only [mo2HalfState_apply]
  norm_num

/-- Explicit 4-state family on the non-Boolean IOML `ModularM (Fin 2 ⊕ Fin 2)` that is rich (and
hence unital and full), establishing joint non-vacuity of rich/full state hypotheses on finite
non-Boolean IOMLs. -/
noncomputable def mo2RichStates : Set (State (_root_.ModularM (Fin 2 ⊕ Fin 2))) :=
  { mkMO2 1 (1 / 2)
      (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩),
    mkMO2 (1 / 2) 1
      (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩),
    mkMO2 0 (1 / 2)
      (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩),
    mkMO2 (1 / 2) 0
      (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) }

private lemma mo2_cases_of_not_leL {x y : _root_.ModularM (Fin 2 ⊕ Fin 2)}
    (h : ¬ leL x y) : x ≠ .bot ∧ y ≠ .top ∧ x ≠ y := by
  rw [ComplOrthomodularLattice.toImplicativeOrthomodularLattice_leL, _root_.ModularM.le_def] at h
  push Not at h
  exact h

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | _, hi⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- `mo2RichStates` is a rich set of states on `ModularM (Fin 2 ⊕ Fin 2)`. -/
theorem isRich_mo2RichStates : IsRich mo2RichStates := by
  intro x y hnle
  obtain ⟨hxbot, hytop, hxy⟩ := mo2_cases_of_not_leL hnle
  rcases x with _ | (i | i) | _
  · exact absurd rfl hxbot
  · rcases fin2_cases i with rfl | rfl
    · refine ⟨mkMO2 1 (1 / 2)
          (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩),
        by simp only [mo2RichStates, Set.mem_insert_iff, Set.mem_singleton_iff, true_or], ?_, ?_⟩
      · simp only [mkMO2_apply]; split_ifs <;> rfl
      · rcases y with _ | (j | j) | _
        · simp only [mkMO2_apply]; norm_num
        · rcases fin2_cases j with rfl | rfl
          · exact absurd rfl hxy
          · simp only [mkMO2_apply]; split_ifs with hj
            · exact absurd hj (by decide)
            · norm_num
        · rcases fin2_cases j with rfl | rfl <;>
            simp only [mkMO2_apply] <;> split_ifs <;> norm_num
        · exact absurd rfl hytop
    · refine ⟨mkMO2 (1 / 2) 1
          (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩),
        by simp only [mo2RichStates, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
          or_true], ?_, ?_⟩
      · simp only [mkMO2_apply]; split_ifs with hi
        · exact absurd hi (by decide)
        · rfl
      · rcases y with _ | (j | j) | _
        · simp only [mkMO2_apply]; norm_num
        · rcases fin2_cases j with rfl | rfl
          · simp only [mkMO2_apply]; split_ifs with hj
            · norm_num
            · exact absurd trivial hj
          · exact absurd rfl hxy
        · rcases fin2_cases j with rfl | rfl <;>
            simp only [mkMO2_apply] <;> split_ifs <;> norm_num
        · exact absurd rfl hytop
  · rcases fin2_cases i with rfl | rfl
    · refine ⟨mkMO2 0 (1 / 2)
          (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩),
        by simp only [mo2RichStates, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
          or_true], ?_, ?_⟩
      · simp only [mkMO2_apply]; split_ifs <;> norm_num
      · rcases y with _ | (j | j) | _
        · simp only [mkMO2_apply]; norm_num
        · rcases fin2_cases j with rfl | rfl <;>
            simp only [mkMO2_apply] <;> split_ifs <;> norm_num
        · rcases fin2_cases j with rfl | rfl
          · exact absurd rfl hxy
          · simp only [mkMO2_apply]; split_ifs with hj
            · exact absurd hj (by decide)
            · norm_num
        · exact absurd rfl hytop
    · refine ⟨mkMO2 (1 / 2) 0
          (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩),
        by simp only [mo2RichStates, Set.mem_insert_iff, Set.mem_singleton_iff, or_true], ?_, ?_⟩
      · simp only [mkMO2_apply]; split_ifs with hi
        · exact absurd hi (by decide)
        · norm_num
      · rcases y with _ | (j | j) | _
        · simp only [mkMO2_apply]; norm_num
        · rcases fin2_cases j with rfl | rfl <;>
            simp only [mkMO2_apply] <;> split_ifs <;> norm_num
        · rcases fin2_cases j with rfl | rfl
          · simp only [mkMO2_apply]; split_ifs with hj
            · norm_num
            · exact absurd trivial hj
          · exact absurd rfl hxy
        · exact absurd rfl hytop
  · rcases y with _ | (j | j) | _
    · refine ⟨mkMO2 1 (1 / 2)
          (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩),
        by simp only [mo2RichStates, Set.mem_insert_iff, Set.mem_singleton_iff, true_or], rfl, ?_⟩
      simp only [mkMO2_apply]; norm_num
    · rcases fin2_cases j with rfl | rfl
      · refine ⟨mkMO2 0 (1 / 2)
            (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩),
          by simp only [mo2RichStates, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
            or_true], rfl, ?_⟩
        simp only [mkMO2_apply]; split_ifs <;> norm_num
      · refine ⟨mkMO2 1 (1 / 2)
            (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩),
          by simp only [mo2RichStates, Set.mem_insert_iff, Set.mem_singleton_iff, true_or],
          rfl, ?_⟩
        simp only [mkMO2_apply]; split_ifs with hj
        · exact absurd hj (by decide)
        · norm_num
    · rcases fin2_cases j with rfl | rfl <;>
        refine ⟨mkMO2 1 (1 / 2)
            (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩),
          by simp only [mo2RichStates, Set.mem_insert_iff, Set.mem_singleton_iff, true_or],
          rfl, ?_⟩ <;>
        simp only [mkMO2_apply] <;> split_ifs <;> norm_num
    · exact absurd rfl hytop

end State

namespace ClosedSubmodule

section HilbertProjectionHelper

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

private lemma starProjection_compl_sup_of_le {K M : ClosedSubmodule 𝕜 E}
    (hMK : M.toSubmodule ≤ K.toSubmodule) (u : E) :
    (Kᶜ ⊔ M).toSubmodule.starProjection u =
      (Submodule.orthogonal K.toSubmodule).starProjection u + M.toSubmodule.starProjection u := by
  let v : E :=
    (Submodule.orthogonal K.toSubmodule).starProjection u + M.toSubmodule.starProjection u
  let z : E := K.toSubmodule.starProjection u - M.toSubmodule.starProjection u
  have hv_mem : v ∈ (Kᶜ ⊔ M).toSubmodule := by
    have hv1 : (Submodule.orthogonal K.toSubmodule).starProjection u ∈ (Kᶜ ⊔ M).toSubmodule :=
      (le_sup_left : Kᶜ ≤ Kᶜ ⊔ M)
        ((Submodule.orthogonal K.toSubmodule).starProjection_apply_mem u)
    have hv2 : M.toSubmodule.starProjection u ∈ (Kᶜ ⊔ M).toSubmodule :=
      (le_sup_right : M ≤ Kᶜ ⊔ M) (M.toSubmodule.starProjection_apply_mem u)
    exact (Kᶜ ⊔ M).toSubmodule.add_mem hv1 hv2
  have hz_mem : z ∈ Submodule.orthogonal (Kᶜ ⊔ M).toSubmodule := by
    have hsub : Submodule.orthogonal (Kᶜ ⊔ M).toSubmodule = ((Kᶜ ⊔ M)ᶜ).toSubmodule := rfl
    have hcomp : (Kᶜ ⊔ M)ᶜ = K ⊓ Mᶜ := by
      let L : ComplOrthomodularLattice (ClosedSubmodule 𝕜 E) :=
        ClosedSubmodule.instOrthomodularLattice
      rw [@Ortholattice.compl_sup _ L.toOrtholattice, @Ortholattice.compl_compl _ L.toOrtholattice]
    rw [hsub, hcomp, ClosedSubmodule.toSubmodule_inf]
    refine ⟨K.toSubmodule.sub_mem (K.toSubmodule.starProjection_apply_mem u)
      (hMK (M.toSubmodule.starProjection_apply_mem u)), ?_⟩
    have hz_eq :
        z = (u - M.toSubmodule.starProjection u) - (u - K.toSubmodule.starProjection u) := by
      dsimp only [z]
      abel
    rw [hz_eq]
    exact (Submodule.orthogonal M.toSubmodule).sub_mem
      (Submodule.sub_starProjection_mem_orthogonal u)
      (Submodule.orthogonal_le hMK (Submodule.sub_starProjection_mem_orthogonal u))
  have huvz : u = v + z := by
    dsimp only [v, z]
    rw [Submodule.starProjection_orthogonal_val]
    abel
  exact Submodule.eq_starProjection_of_mem_orthogonal' hv_mem hz_mem huvz

end HilbertProjectionHelper

section HilbertVectorStates

open scoped HilbertIOML

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

private lemma imp_eq_compl_sup (K M : ClosedSubmodule 𝕜 E) : imp K M = Kᶜ ⊔ M :=
  ComplOrthomodularLattice.toImplicativeOrthomodularLattice_imp (ClosedSubmodule 𝕜 E) K M

private lemma bCompl_eq_compl (K : ClosedSubmodule 𝕜 E) : bCompl K = Kᶜ :=
  ComplOrthomodularLattice.toImplicativeOrthomodularLattice_bCompl (ClosedSubmodule 𝕜 E) K

private lemma one_eq_top : (1 : ClosedSubmodule 𝕜 E) = ⊤ :=
  ComplOrthomodularLattice.toImplicativeOrthomodularLattice_one (ClosedSubmodule 𝕜 E)

private lemma leL_iff_toSubmodule_le (K M : ClosedSubmodule 𝕜 E) :
    leL K M ↔ K.toSubmodule ≤ M.toSubmodule := by
  let L : ComplOrthomodularLattice (ClosedSubmodule 𝕜 E) :=
    ClosedSubmodule.instOrthomodularLattice
  rw [leL_iff, bCompl_eq_compl, imp_eq_compl_sup, bCompl_eq_compl,
    @Ortholattice.compl_sup _ L.toOrtholattice,
    @Ortholattice.compl_compl _ L.toOrtholattice,
    @Ortholattice.compl_compl _ L.toOrtholattice]
  change (K : ClosedSubmodule 𝕜 E) = K ⊓ M ↔ K.toSubmodule ≤ M.toSubmodule
  rw [eq_comm, ← ClosedSubmodule.toSubmodule_injective.eq_iff, ClosedSubmodule.toSubmodule_inf]
  exact inf_eq_left

/-- Quantum vector state $K \mapsto \|P_K u\|^2$ on the closed subspaces `ClosedSubmodule 𝕜 E` of a
Hilbert space $E$ induced by a unit vector $u \in E$. -/
noncomputable def vectorState (u : E) (hu : ‖u‖ = 1) : State (ClosedSubmodule 𝕜 E) where
  toFun K := ‖K.toSubmodule.starProjection u‖ ^ 2
  mem_Icc' K := by
    refine ⟨sq_nonneg _, ?_⟩
    have hpy := K.toSubmodule.norm_sq_eq_add_norm_sq_starProjection u
    rw [hu, one_pow] at hpy
    linarith [sq_nonneg ‖(Submodule.orthogonal K.toSubmodule).starProjection u‖]
  map_one' := by
    rw [one_eq_top]
    change ‖(⊤ : Submodule 𝕜 E).starProjection u‖ ^ 2 = 1
    rw [Submodule.starProjection_top, ContinuousLinearMap.id_apply, hu, one_pow]
  map_imp_of_leL' K M hMK := by
    have hMK' : M.toSubmodule ≤ K.toSubmodule := (leL_iff_toSubmodule_le M K).1 hMK
    rw [imp_eq_compl_sup, bCompl_eq_compl, starProjection_compl_sup_of_le hMK' u]
    have hinner : inner 𝕜 ((Submodule.orthogonal K.toSubmodule).starProjection u)
        (M.toSubmodule.starProjection u) = 0 :=
      inner_eq_zero_symm.2 (((Submodule.orthogonal K.toSubmodule).starProjection_apply_mem u) _
        (hMK' (M.toSubmodule.starProjection_apply_mem u)))
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      ((Submodule.orthogonal K.toSubmodule).starProjection u)
      (M.toSubmodule.starProjection u) hinner
    change ‖(Submodule.orthogonal K.toSubmodule).starProjection u +
        M.toSubmodule.starProjection u‖ ^ 2 =
      ‖(Submodule.orthogonal K.toSubmodule).starProjection u‖ ^ 2 +
        ‖M.toSubmodule.starProjection u‖ ^ 2
    simpa only [sq] using hsq

@[simp]
private lemma vectorState_apply (u : E) (hu : ‖u‖ = 1) (K : ClosedSubmodule 𝕜 E) :
    vectorState (𝕜 := 𝕜) u hu K = ‖K.toSubmodule.starProjection u‖ ^ 2 :=
  rfl

/-- Every quantum vector state on `ClosedSubmodule 𝕜 E` is a Jauch-Piron state. -/
theorem isJauchPiron_vectorState (u : E) (hu : ‖u‖ = 1) :
    IsJauchPiron (vectorState (𝕜 := 𝕜) u hu) := by
  intro K M hK hM
  simp only [vectorState_apply] at hK hM ⊢
  have huK : u ∈ K.toSubmodule := by
    rw [Submodule.mem_iff_norm_starProjection, hu]
    nlinarith [norm_nonneg (K.toSubmodule.starProjection u)]
  have hpM0 : M.toSubmodule.starProjection u = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg (M.toSubmodule.starProjection u)]
  have huM : u ∈ Submodule.orthogonal M.toSubmodule :=
    (Submodule.starProjection_apply_eq_zero_iff M.toSubmodule).1 hpM0
  have hu_orth : u ∈ Submodule.orthogonal (imp K M).toSubmodule := by
    have hsub : Submodule.orthogonal (imp K M).toSubmodule = ((imp K M)ᶜ).toSubmodule := rfl
    have hcomp : (imp K M)ᶜ = K ⊓ Mᶜ := by
      let L : ComplOrthomodularLattice (ClosedSubmodule 𝕜 E) :=
        ClosedSubmodule.instOrthomodularLattice
      rw [imp_eq_compl_sup, @Ortholattice.compl_sup _ L.toOrtholattice,
        @Ortholattice.compl_compl _ L.toOrtholattice]
    rw [hsub, hcomp, ClosedSubmodule.toSubmodule_inf]
    exact ⟨huK, huM⟩
  have hp0 : (imp K M).toSubmodule.starProjection u = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (imp K M).toSubmodule).2 hu_orth
  rw [hp0, norm_zero]
  norm_num

end HilbertVectorStates

open scoped HilbertIOML in
/-- The family of all quantum vector states on `ClosedSubmodule 𝕜 E`. -/
def vectorStates (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] : Set (State (ClosedSubmodule 𝕜 E)) :=
  {s | ∃ (u : E) (hu : ‖u‖ = 1), s = vectorState (𝕜 := 𝕜) u hu}

section HilbertVectorRichness

open scoped HilbertIOML

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The family of quantum vector states on `ClosedSubmodule 𝕜 E` is rich (hence unital and full)
on every Hilbert space `E`. -/
theorem isRich_vectorStates : IsRich (vectorStates 𝕜 E) := by
  intro K M hnle
  rw [leL_iff_toSubmodule_le] at hnle
  have hex : ∃ v ∈ K.toSubmodule, v ∉ M.toSubmodule := by
    by_contra h
    push Not at h
    exact hnle (fun v hv ↦ h v hv)
  rcases hex with ⟨v, hvK, hvM⟩
  have hv0 : v ≠ 0 := fun h0 ↦ hvM (h0 ▸ M.toSubmodule.zero_mem)
  let c : 𝕜 := ((‖v‖⁻¹ : ℝ) : 𝕜)
  let u : E := c • v
  have hc_norm : ‖c‖ = ‖v‖⁻¹ := by
    dsimp only [c]
    rw [RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 (norm_nonneg v))]
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, hc_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
  have huK : u ∈ K.toSubmodule := K.toSubmodule.smul_mem c hvK
  have huM : u ∉ M.toSubmodule := by
    intro huM'
    have hv_mem : ((‖v‖ : ℝ) : 𝕜) • u ∈ M.toSubmodule := M.toSubmodule.smul_mem _ huM'
    have hv_eq : ((‖v‖ : ℝ) : 𝕜) • u = v := by
      dsimp only [u, c]
      rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0),
        RCLike.ofReal_one, one_smul]
    rw [hv_eq] at hv_mem
    exact hvM hv_mem
  refine ⟨vectorState (𝕜 := 𝕜) u hu, ⟨u, hu, rfl⟩, ?_, ?_⟩
  · simp only [vectorState_apply, Submodule.starProjection_eq_self_iff.2 huK, hu, one_pow]
  · simp only [vectorState_apply]
    intro h1
    have hnorm : ‖M.toSubmodule.starProjection u‖ = ‖u‖ := by
      rw [hu]
      nlinarith [norm_nonneg (M.toSubmodule.starProjection u)]
    exact huM ((Submodule.mem_iff_norm_starProjection M.toSubmodule u).2 hnorm)

end HilbertVectorRichness

end ClosedSubmodule

end ConcreteWitnesses

end Papers.arxiv_2503_00006

end
