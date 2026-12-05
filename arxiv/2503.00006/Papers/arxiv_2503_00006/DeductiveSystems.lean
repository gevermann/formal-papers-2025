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

public import Papers.arxiv_2503_00006.CompatibilityModels

/-!
# Deductive Systems of Implicative-Orthomodular Lattices

This module formalizes Section 3 of Lavinia Corina Ciungu's preprint
*Classification of states on certain orthomodular structures* (`arXiv:2503.00006`), introducing
order deductive systems, q-deductive systems, p-deductive systems, and deductive systems on
implicative involutive BE algebras, establishing their structural equivalences, and characterizing
implicative-orthomodular lattices and implicative-Boolean algebras via properties $(P_1)$ and
$(P_2)$.

## Main declarations

- `Papers.arxiv_2503_00006.SatisfiesF1`, `Papers.arxiv_2503_00006.SatisfiesF2`,
  `Papers.arxiv_2503_00006.SatisfiesF3`, `Papers.arxiv_2503_00006.SatisfiesF1'`,
  `Papers.arxiv_2503_00006.SatisfiesF4`, `Papers.arxiv_2503_00006.SatisfiesP1`,
  `Papers.arxiv_2503_00006.SatisfiesP2`: closure and join properties $(F_1)$, $(F_2)$, $(F_3)$,
  $(F_1')$, $(F_4)$, $(P_1)$, and $(P_2)$ on subsets of an involutive BE algebra.
- `Papers.arxiv_2503_00006.IsOrderDeductiveSystem`,
  `Papers.arxiv_2503_00006.IsQDeductiveSystem`,
  `Papers.arxiv_2503_00006.IsPDeductiveSystem`,
  `Papers.arxiv_2503_00006.IsDeductiveSystem`: predicates defining order deductive systems,
  q-deductive systems, p-deductive systems, and deductive systems.
- `Papers.arxiv_2503_00006.orderDeductiveSystems`,
  `Papers.arxiv_2503_00006.qDeductiveSystems`,
  `Papers.arxiv_2503_00006.pDeductiveSystems`,
  `Papers.arxiv_2503_00006.deductiveSystems`: collections $\mathcal{DS}_o(X)$,
  $\mathcal{DS}_q(X)$, $\mathcal{DS}_p(X)$, and $\mathcal{DS}(X)$ with `@[simp]` membership
  lemmas `mem_orderDeductiveSystems`, `mem_qDeductiveSystems`, `mem_pDeductiveSystems`, and
  `mem_deductiveSystems`.
- `Papers.arxiv_2503_00006.satisfiesF1_iff_satisfiesF1'`: equivalence $(F_1) \iff (F_1')$ in
  implicative-orthomodular lattices.
- `Papers.arxiv_2503_00006.deductiveSystems_eq_pDeductiveSystems`,
  `Papers.arxiv_2503_00006.pDeductiveSystems_subset_qDeductiveSystems`,
  `Papers.arxiv_2503_00006.deductiveSystem_tfae`: equality $\mathcal{DS}(X) = \mathcal{DS}_p(X)$,
  inclusion $\mathcal{DS}_p(X) \subseteq \mathcal{DS}_q(X)$, and TFAE characterization of
  deductive systems.
- `Papers.arxiv_2503_00006.principalOrderFilter`,
  `Papers.arxiv_2503_00006.mem_principalOrderFilter`,
  `Papers.arxiv_2503_00006.principalOrderFilter_mem_orderDeductiveSystems`: principal order
  filters $[x, 1] = \{z \mid x \le_L z\}$ as order deductive systems.
- `Papers.arxiv_2503_00006.ioml_iff_forall_orderDeductiveSystem_P1`,
  `Papers.arxiv_2503_00006.iba_iff_forall_orderDeductiveSystem_P2`,
  `Papers.arxiv_2503_00006.ioml_iff_orderDeductiveSystem_P1_separation`,
  `Papers.arxiv_2503_00006.iba_iff_orderDeductiveSystem_P2_separation`: characterizations of
  implicative-orthomodular lattices and implicative-Boolean algebras via order deductive systems
  satisfying $(P_1)$ and $(P_2)$ and via separation of $\nleqslant_L$-pairs.

## Source correspondence

- Definition `\ref{dsioml-10}`: `SatisfiesF1`, `SatisfiesF2`, `SatisfiesF3`,
  `IsOrderDeductiveSystem`, `IsQDeductiveSystem`, `IsPDeductiveSystem`.
- Proposition `\ref{dsioml-10-10}`: `SatisfiesF1'`, `satisfiesF1_iff_satisfiesF1'`.
- Definition `\ref{dsioml-20}` and remarks: `IsDeductiveSystem`, `orderDeductiveSystems`,
  `qDeductiveSystems`, `pDeductiveSystems`, `deductiveSystems`,
  `deductiveSystems_eq_pDeductiveSystems`, `pDeductiveSystems_subset_qDeductiveSystems`.
- Proposition `\ref{dsioml-30}`: `SatisfiesF4`, `deductiveSystem_tfae`.
- Properties `(P_1)` and `(P_2)` and Theorem `\ref{dsioml-40}`: `SatisfiesP1`, `SatisfiesP2`,
  `principalOrderFilter`, `principalOrderFilter_mem_orderDeductiveSystems`,
  `ioml_iff_forall_orderDeductiveSystem_P1`, `iba_iff_forall_orderDeductiveSystem_P2`.
- Theorem `\ref{dsioml-50}`: `ioml_iff_orderDeductiveSystem_P1_separation`,
  `iba_iff_orderDeductiveSystem_P2_separation`.

## Formalization Notes

- Theorem `\ref{dsioml-40}`(1) (`ioml_iff_forall_orderDeductiveSystem_P1`): in the compiled source
  proof (`arXiv:2503.00006`, Section 3), the intermediate identity
  $x^* \Cap y^* = ((x^* \to y^*) \to y^*)^*$ is asserted when expanding $x \to (x^* \Cap y^*)$.
  By definition of $\Cap$, $a \Cap b = ((a^* \to b^*) \to b^*)^*$, so
  $x^* \Cap y^* = ((x^{**} \to y^{**}) \to y^{**})^* = ((x \to y) \to y)^* = (x \Cup y)^*$,
  whereas $((x^* \to y^*) \to y^*)^* = x \Cap y$; in `Bool` at $x = y = \mathrm{true}$ (where
  $y \le_L x$ holds), $x \to (x^* \Cap y^*) = \mathrm{false}$ whereas
  $x \to ((x^* \to y^*) \to y^*)^* = \mathrm{true}$. The theorem statement itself holds and is
  proved directly via `ioml_tfae_leL`, `bCompl_imp_comm`, `imp_left_comm`, and
  `ImplicativeBEAlgebra.imp_imp_eq_self`.
-/

public section

namespace Papers.arxiv_2503_00006

open BEAlgebra BoundedBEAlgebra _root_.InvolutiveBEAlgebra QuantumWajsbergAlgebra
open ImplicativeInvolutiveBEAlgebra ImplicativeOrthomodularLattice

section DeductiveSystemDefs

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- Closure property `(F_1)`: if $x \in F$ and $x \le_L y$, then $y \in F$. -/
def SatisfiesF1 (F : Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ F → leL x y → y ∈ F

/-- Definitional characterization of `SatisfiesF1`. -/
lemma satisfiesF1_iff (F : Set X) :
    SatisfiesF1 F ↔ ∀ ⦃x y : X⦄, x ∈ F → leL x y → y ∈ F :=
  Iff.rfl

/-- Closure property `(F_2)`: if $x, y \in F$, then $(x \to y^*)^* \in F$. -/
def SatisfiesF2 (F : Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ F → y ∈ F → bCompl (imp x (bCompl y)) ∈ F

/-- Definitional characterization of `SatisfiesF2`. -/
lemma satisfiesF2_iff (F : Set X) :
    SatisfiesF2 F ↔ ∀ ⦃x y : X⦄, x ∈ F → y ∈ F → bCompl (imp x (bCompl y)) ∈ F :=
  Iff.rfl

/-- Closure property `(F_3)`: if $x \in F$ and $y \in X$, then $x \Cup y \in F$. -/
def SatisfiesF3 (F : Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ F → cup x y ∈ F

/-- Definitional characterization of `SatisfiesF3`. -/
lemma satisfiesF3_iff (F : Set X) :
    SatisfiesF3 F ↔ ∀ ⦃x y : X⦄, x ∈ F → cup x y ∈ F :=
  Iff.rfl

/-- Closure property `(F_1')`: if $x \in F$ and $y \in X$, then $y \to x \in F$. -/
def SatisfiesF1' (F : Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ F → imp y x ∈ F

/-- Definitional characterization of `SatisfiesF1'`. -/
lemma satisfiesF1'_iff (F : Set X) :
    SatisfiesF1' F ↔ ∀ ⦃x y : X⦄, x ∈ F → imp y x ∈ F :=
  Iff.rfl

/-- Closure property `(F_4)`: if $x \in F$ and $x \le y$, then $y \in F$. -/
def SatisfiesF4 (F : Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ F → x ≤ y → y ∈ F

/-- Definitional characterization of `SatisfiesF4`. -/
lemma satisfiesF4_iff (F : Set X) :
    SatisfiesF4 F ↔ ∀ ⦃x y : X⦄, x ∈ F → x ≤ y → y ∈ F :=
  Iff.rfl

/-- Join property `(P_1)`: if $x \in F$ and $y \le_L x$, then $x \Cup y \in F$. -/
def SatisfiesP1 (F : Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ F → leL y x → cup x y ∈ F

/-- Definitional characterization of `SatisfiesP1`. -/
lemma satisfiesP1_iff (F : Set X) :
    SatisfiesP1 F ↔ ∀ ⦃x y : X⦄, x ∈ F → leL y x → cup x y ∈ F :=
  Iff.rfl

/-- Join property `(P_2)`: if $x \in F$ and $y \in X$, then $x \Cup y \in F$. -/
def SatisfiesP2 (F : Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ F → cup x y ∈ F

/-- Definitional characterization of `SatisfiesP2`. -/
lemma satisfiesP2_iff (F : Set X) :
    SatisfiesP2 F ↔ ∀ ⦃x y : X⦄, x ∈ F → cup x y ∈ F :=
  Iff.rfl

/-- An *order deductive system* (o-DS) is a nonempty subset $F \subseteq X$ satisfying `(F_1)`. -/
def IsOrderDeductiveSystem (F : Set X) : Prop :=
  F.Nonempty ∧ SatisfiesF1 F

/-- Definitional characterization of `IsOrderDeductiveSystem`. -/
lemma isOrderDeductiveSystem_iff (F : Set X) :
    IsOrderDeductiveSystem F ↔ F.Nonempty ∧ SatisfiesF1 F :=
  Iff.rfl

/-- A *q-deductive system* (q-DS) is a nonempty subset $F \subseteq X$ satisfying `(F_1)` and
`(F_2)`. -/
def IsQDeductiveSystem (F : Set X) : Prop :=
  F.Nonempty ∧ SatisfiesF1 F ∧ SatisfiesF2 F

/-- Definitional characterization of `IsQDeductiveSystem`. -/
lemma isQDeductiveSystem_iff (F : Set X) :
    IsQDeductiveSystem F ↔ F.Nonempty ∧ SatisfiesF1 F ∧ SatisfiesF2 F :=
  Iff.rfl

/-- A *p-deductive system* (p-DS) is a nonempty subset $F \subseteq X$ satisfying `(F_1)`,
`(F_2)`, and `(F_3)`. -/
def IsPDeductiveSystem (F : Set X) : Prop :=
  F.Nonempty ∧ SatisfiesF1 F ∧ SatisfiesF2 F ∧ SatisfiesF3 F

/-- Definitional characterization of `IsPDeductiveSystem`. -/
lemma isPDeductiveSystem_iff (F : Set X) :
    IsPDeductiveSystem F ↔ F.Nonempty ∧ SatisfiesF1 F ∧ SatisfiesF2 F ∧ SatisfiesF3 F :=
  Iff.rfl

/-- A *deductive system* (DS) is a subset $F \subseteq X$ containing $1$ and closed under modus
ponens: $x \in F$ and $x \to y \in F$ imply $y \in F$. -/
def IsDeductiveSystem (F : Set X) : Prop :=
  (1 : X) ∈ F ∧ ∀ ⦃x y : X⦄, x ∈ F → imp x y ∈ F → y ∈ F

/-- Definitional characterization of `IsDeductiveSystem`. -/
lemma isDeductiveSystem_iff (F : Set X) :
    IsDeductiveSystem F ↔ (1 : X) ∈ F ∧ ∀ ⦃x y : X⦄, x ∈ F → imp x y ∈ F → y ∈ F :=
  Iff.rfl

end DeductiveSystemDefs

/-- The set $\mathcal{DS}_o(X)$ of all order deductive systems of $X$. -/
def orderDeductiveSystems (X : Type*) [InvolutiveBEAlgebra X] : Set (Set X) :=
  {F | IsOrderDeductiveSystem F}

/-- The set $\mathcal{DS}_q(X)$ of all q-deductive systems of $X$. -/
def qDeductiveSystems (X : Type*) [InvolutiveBEAlgebra X] : Set (Set X) :=
  {F | IsQDeductiveSystem F}

/-- The set $\mathcal{DS}_p(X)$ of all p-deductive systems of $X$. -/
def pDeductiveSystems (X : Type*) [InvolutiveBEAlgebra X] : Set (Set X) :=
  {F | IsPDeductiveSystem F}

/-- The set $\mathcal{DS}(X)$ of all deductive systems of $X$. -/
def deductiveSystems (X : Type*) [InvolutiveBEAlgebra X] : Set (Set X) :=
  {F | IsDeductiveSystem F}

section DeductiveSystemMembership

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- Membership characterization for `orderDeductiveSystems`. -/
@[simp]
lemma mem_orderDeductiveSystems (F : Set X) :
    F ∈ orderDeductiveSystems X ↔ IsOrderDeductiveSystem F :=
  Iff.rfl

/-- Membership characterization for `qDeductiveSystems`. -/
@[simp]
lemma mem_qDeductiveSystems (F : Set X) :
    F ∈ qDeductiveSystems X ↔ IsQDeductiveSystem F :=
  Iff.rfl

/-- Membership characterization for `pDeductiveSystems`. -/
@[simp]
lemma mem_pDeductiveSystems (F : Set X) :
    F ∈ pDeductiveSystems X ↔ IsPDeductiveSystem F :=
  Iff.rfl

/-- Membership characterization for `deductiveSystems`. -/
@[simp]
lemma mem_deductiveSystems (F : Set X) :
    F ∈ deductiveSystems X ↔ IsDeductiveSystem F :=
  Iff.rfl

/-- The principal order filter $[x, 1] = \{z \in X \mid x \le_L z\}$ generated by $x$. -/
def principalOrderFilter (x : X) : Set X :=
  {z | leL x z}

/-- Membership characterization for `principalOrderFilter`. -/
@[simp]
lemma mem_principalOrderFilter (x z : X) :
    z ∈ principalOrderFilter x ↔ leL x z :=
  Iff.rfl

end DeductiveSystemMembership

/-- In an implicative-orthomodular lattice, closure property `(F_1)` is equivalent to `(F_1')`. -/
theorem satisfiesF1_iff_satisfiesF1' {X : Type*} [ImplicativeOrthomodularLattice X] (F : Set X) :
    SatisfiesF1 F ↔ SatisfiesF1' F := by
  constructor
  · intro hF1 x y hx
    exact hF1 hx (leL_imp_right x y)
  · intro hF1' x y hx hxy
    rw [cup_eq_left_of_leL hxy, cup_def]
    exact hF1' (y := imp y x) hx

section ImplicativeDeductiveSystems

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

/-- Every p-deductive system is a q-deductive system:
$\mathcal{DS}_p(X) \subseteq \mathcal{DS}_q(X)$. -/
theorem pDeductiveSystems_subset_qDeductiveSystems :
    pDeductiveSystems X ⊆ qDeductiveSystems X := by
  intro F hF
  rw [mem_pDeductiveSystems, isPDeductiveSystem_iff] at hF
  rw [mem_qDeductiveSystems, isQDeductiveSystem_iff]
  exact ⟨hF.1, hF.2.1, hF.2.2.1⟩

/-- TFAE characterization of deductive systems in an implicative involutive BE algebra. -/
theorem deductiveSystem_tfae (F : Set X) :
    List.TFAE
      [ F ∈ deductiveSystems X,
        F.Nonempty ∧ SatisfiesF2 F ∧ SatisfiesF4 F,
        F.Nonempty ∧ SatisfiesF2 F ∧ SatisfiesF3 F ] := by
  tfae_have 1 → 2 := by
    intro hF
    rw [mem_deductiveSystems, isDeductiveSystem_iff] at hF
    rcases hF with ⟨h1, hmp⟩
    refine ⟨⟨1, h1⟩, ?_, ?_⟩
    · intro x y hx hy
      have himp : imp x (imp y (bCompl (imp x (bCompl y)))) = 1 := by
        rw [imp_imp_eq_bCompl_imp_bCompl_imp, BEAlgebra.imp_self]
      have himpF : imp x (imp y (bCompl (imp x (bCompl y)))) ∈ F := by
        rw [himp]
        exact h1
      exact hmp hy (hmp hx himpF)
    · intro x y hx hxy
      have himpF : imp x y ∈ F := by
        rw [(le_iff_imp_eq_one x y).1 hxy]
        exact h1
      exact hmp hx himpF
  tfae_have 2 → 3 := by
    rintro ⟨hne, hF2, hF4⟩
    refine ⟨hne, hF2, fun x y hx ↦ hF4 hx (le_cup x y)⟩
  tfae_have 3 → 1 := by
    rintro ⟨hne, hF2, hF3⟩
    rw [mem_deductiveSystems, isDeductiveSystem_iff]
    have h1 : (1 : X) ∈ F := by
      rcases hne with ⟨x, hx⟩
      have hcup : cup x 1 ∈ F := hF3 hx
      rwa [cup_one] at hcup
    refine ⟨h1, fun x y hx hxy ↦ ?_⟩
    have hz : bCompl (imp x (bCompl (imp x y))) ∈ F := hF2 hx hxy
    have hzy : imp (bCompl (imp x (bCompl (imp x y)))) y = 1 := by
      calc
        imp (bCompl (imp x (bCompl (imp x y)))) y
          = imp (bCompl y) (imp x (bCompl (imp x y))) := bCompl_imp_comm _ _
        _ = imp x (imp (bCompl y) (bCompl (imp x y))) := imp_left_comm _ _ _
        _ = imp x (imp (imp x y) y) := by rw [bCompl_imp_bCompl]
        _ = imp (imp x y) (imp x y) := imp_left_comm _ _ _
        _ = 1 := BEAlgebra.imp_self _
    have hcup : cup (bCompl (imp x (bCompl (imp x y)))) y ∈ F := hF3 hz
    rwa [cup_def, hzy, one_imp] at hcup
  tfae_finish

/-- The deductive systems coincide with the p-deductive systems:
$\mathcal{DS}(X) = \mathcal{DS}_p(X)$. -/
theorem deductiveSystems_eq_pDeductiveSystems :
    deductiveSystems X = pDeductiveSystems X := by
  ext F
  constructor
  · intro hF
    have h3 : F.Nonempty ∧ SatisfiesF2 F ∧ SatisfiesF3 F :=
      ((deductiveSystem_tfae F).out 1 3).1 hF
    rw [mem_deductiveSystems, isDeductiveSystem_iff] at hF
    rw [mem_pDeductiveSystems, isPDeductiveSystem_iff]
    refine ⟨h3.1, ?_, h3.2.1, h3.2.2⟩
    intro x y hx hle
    have himpF : imp x y ∈ F := by
      rw [(le_iff_imp_eq_one x y).1 (le_of_leL hle)]
      exact hF.1
    exact hF.2 hx himpF
  · intro hF
    rw [mem_pDeductiveSystems, isPDeductiveSystem_iff] at hF
    have h3 : F.Nonempty ∧ SatisfiesF2 F ∧ SatisfiesF3 F := ⟨hF.1, hF.2.2.1, hF.2.2.2⟩
    exact ((deductiveSystem_tfae F).out 3 1).1 h3

/-- Every principal order filter $[x, 1]$ is an order deductive system. -/
lemma principalOrderFilter_mem_orderDeductiveSystems (x : X) :
    principalOrderFilter x ∈ orderDeductiveSystems X := by
  rw [mem_orderDeductiveSystems, isOrderDeductiveSystem_iff]
  exact ⟨⟨x, leL_refl x⟩, fun _ _ hy hyz ↦ leL_trans hy hyz⟩

/-- An implicative involutive BE algebra is an implicative-orthomodular lattice if and only if
every order deductive system satisfies `(P_1)`. -/
theorem ioml_iff_forall_orderDeductiveSystem_P1 :
    SatisfiesIOM X ↔ ∀ F ∈ orderDeductiveSystems X, SatisfiesP1 F := by
  constructor
  · intro hIOM F _ x y hx hyx
    have hcup : ∀ a b : X, leL a b → b = cup b a :=
      ((ioml_tfae_leL (X := X)).out 1 3).1 hIOM
    rw [← hcup y x hyx]
    exact hx
  · intro hP1
    refine ((ioml_tfae_leL (X := X)).out 3 1).1 (fun y x hyx ↦ ?_)
    have hmem : principalOrderFilter x ∈ orderDeductiveSystems X :=
      principalOrderFilter_mem_orderDeductiveSystems x
    have hcup : cup x y ∈ principalOrderFilter x :=
      hP1 (principalOrderFilter x) hmem (mem_principalOrderFilter x x |>.2 (leL_refl x)) hyx
    rw [mem_principalOrderFilter] at hcup
    have h1 : imp (bCompl y) x = x := by
      have hyx' := (leL_iff_bCompl_leL_bCompl y x).1 hyx
      rw [leL_iff_bCompl_eq, bCompl_bCompl] at hyx'
      exact hyx'.symm
    have h2 : cup x y = imp (bCompl x) (cup x y) := by
      have hcup' := (leL_iff_bCompl_leL_bCompl x (cup x y)).1 hcup
      rw [leL_iff_bCompl_eq, bCompl_bCompl] at hcup'
      exact hcup'
    calc
      x = imp (imp x y) x := (ImplicativeBEAlgebra.imp_imp_eq_self x y).symm
      _ = imp (imp x y) (imp (bCompl y) x) := by rw [h1]
      _ = imp (imp x y) (imp (bCompl x) y) := by rw [bCompl_imp_comm]
      _ = imp (bCompl x) (imp (imp x y) y) := imp_left_comm _ _ _
      _ = imp (bCompl x) (cup x y) := by rw [cup_def]
      _ = cup x y := h2.symm

/-- An implicative involutive BE algebra is an implicative-Boolean algebra if and only if every
order deductive system satisfies `(P_2)`. -/
theorem iba_iff_forall_orderDeductiveSystem_P2 :
    (SatisfiesIOM X ∧ BEAlgebra.IsSupComm X) ↔
      ∀ F ∈ orderDeductiveSystems X, SatisfiesP2 F := by
  constructor
  · rintro ⟨_, hSup⟩ F hF x y hx
    rw [mem_orderDeductiveSystems, isOrderDeductiveSystem_iff] at hF
    have hle : leL x (cup y x) := by
      rw [cup_def]
      exact leL_imp_right x (imp y x)
    rw [(BEAlgebra.isSupComm_iff.1 hSup) y x] at hle
    exact hF.2 hx hle
  · intro hP2
    have hP1 : ∀ F ∈ orderDeductiveSystems X, SatisfiesP1 F :=
      fun F hF _ _ hx _ ↦ hP2 F hF hx
    have hIOM : SatisfiesIOM X := ioml_iff_forall_orderDeductiveSystem_P1.2 hP1
    refine ⟨hIOM, (BEAlgebra.isSupComm_iff).2 (fun x y ↦ ?_)⟩
    have hmem : principalOrderFilter x ∈ orderDeductiveSystems X :=
      principalOrderFilter_mem_orderDeductiveSystems x
    have hcup : cup x y ∈ principalOrderFilter x :=
      hP2 (principalOrderFilter x) hmem (mem_principalOrderFilter x x |>.2 (leL_refl x))
    rw [mem_principalOrderFilter] at hcup
    let A := ImplicativeOrthomodularLattice.ofIOM hIOM
    let Q := ImplicativeOrthomodularLattice.toQuantumWajsbergAlgebra A
    have hfix : cup x y = cup (cup x y) x :=
      @ImplicativeOrthomodularLattice.cup_eq_left_of_leL X A x (cup x y) hcup
    calc
      cup x y = cup (cup x y) x := hfix
      _ = imp (imp (cup x y) x) x := cup_def _ _
      _ = imp (imp (bCompl x) (bCompl (cup x y))) x := by rw [bCompl_imp_bCompl]
      _ = imp (imp (bCompl x) (cap (bCompl x) (bCompl y))) x := by rw [bCompl_cup]
      _ = imp (imp (bCompl x) (bCompl y)) x := by
        rw [@QuantumWajsbergAlgebra.imp_cap_left X Q (bCompl x) (bCompl y)]
      _ = imp (imp y x) x := by rw [bCompl_imp_bCompl]
      _ = cup y x := (cup_def y x).symm

/-- Counterexample to the erroneous identity $x^* \Cap y^* = ((x^* \to y^*) \to y^*)^*$
under $y \le_L x$, witnessed on `Bool` at $x = y = \mathrm{true}$. -/
lemma not_bCompl_cap_bCompl_eq_bool :
    ∃ x y : Bool, leL y x ∧
      imp x (cap (bCompl x) (bCompl y)) ≠
        imp x (bCompl (imp (imp (bCompl x) (bCompl y)) (bCompl y))) := by
  refine ⟨true, true, leL_refl true, ?_⟩
  simp only [cap_def, Bool.bCompl_eq, Bool.imp_eq]
  decide

/-- Separation characterization of implicative-orthomodular lattices via order deductive systems
satisfying `(P_1)`. -/
theorem ioml_iff_orderDeductiveSystem_P1_separation :
    SatisfiesIOM X ↔
      ∀ x y : X, ¬ leL y x →
        ∃ F ∈ orderDeductiveSystems X, SatisfiesP1 F ∧ y ∈ F ∧ x ∉ F := by
  constructor
  · intro hIOM x y hnle
    refine ⟨principalOrderFilter y, principalOrderFilter_mem_orderDeductiveSystems y,
      ioml_iff_forall_orderDeductiveSystem_P1.1 hIOM _
        (principalOrderFilter_mem_orderDeductiveSystems y),
      leL_refl y, hnle⟩
  · intro hsep
    refine ioml_iff_forall_orderDeductiveSystem_P1.2 (fun F hF a b ha hba ↦ ?_)
    by_contra hnot
    have hnle : ¬ leL a (cup a b) := by
      intro hle
      rw [mem_orderDeductiveSystems, isOrderDeductiveSystem_iff] at hF
      exact hnot (hF.2 ha hle)
    rcases hsep (cup a b) a hnle with ⟨G, _, hGP1, haG, hnotG⟩
    exact hnotG (hGP1 haG hba)

/-- Separation characterization of implicative-Boolean algebras via order deductive systems
satisfying `(P_2)`. -/
theorem iba_iff_orderDeductiveSystem_P2_separation :
    (SatisfiesIOM X ∧ BEAlgebra.IsSupComm X) ↔
      ∀ x y : X, ¬ leL y x →
        ∃ F ∈ orderDeductiveSystems X, SatisfiesP2 F ∧ y ∈ F ∧ x ∉ F := by
  constructor
  · intro hIBA x y hnle
    refine ⟨principalOrderFilter y, principalOrderFilter_mem_orderDeductiveSystems y,
      iba_iff_forall_orderDeductiveSystem_P2.1 hIBA _
        (principalOrderFilter_mem_orderDeductiveSystems y),
      leL_refl y, hnle⟩
  · intro hsep
    refine iba_iff_forall_orderDeductiveSystem_P2.2 (fun F hF a b ha ↦ ?_)
    by_contra hnot
    have hnle : ¬ leL a (cup a b) := by
      intro hle
      rw [mem_orderDeductiveSystems, isOrderDeductiveSystem_iff] at hF
      exact hnot (hF.2 ha hle)
    rcases hsep (cup a b) a hnle with ⟨G, _, hGP2, haG, hnotG⟩
    exact hnotG (hGP2 haG)

end ImplicativeDeductiveSystems

end Papers.arxiv_2503_00006

end
