module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bishop, Eduard Schesler, "A branch
   group with unsolvable conjugacy problem", arXiv:2509.12161, https://arxiv.org/abs/2509.12161v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupAction.RootedTree.SphericallyHomogeneous.Branch
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.Generators

/-!
# Alphabets, Level Actions, Sections, and Rigid Lifts (`arXiv:2509.12161v2`)

Core definitions and foundational API for Alex Bishop and Eduard Schesler, *A branch group with
unsolvable conjugacy problem* (`arXiv:2509.12161v2`), covering Sections 3 and 4.1.

1. **Residual chains and alphabets**: `ResidualChain G` (`ofResiduallyFinite` for finitely generated
   residually finite groups), quotients `Q N n := G ⧸ N.N n`, extra letters `Extra5` and `Letter6`,
   `AltLetter6 := alternatingGroup Letter6`, `HGroup G := G × AltLetter6`, and levelwise finite
   alphabets `Alphabet N n := Q N n ⊕ Extra5` (with 0-based `n` matching paper `n + 1`).
2. **Level actions $\lambda_n$, $\varphi_n$, and $\psi_n$**: left coset action `lambdaAction`,
   parity-adjusted even permutation `phiAction : G →* alternatingGroup (Alphabet N n)`, and
   embedding `psiAction : AltLetter6 →* alternatingGroup (Alphabet N n)`.
3. **Shifted sections and rigid lifts**: single-letter sections `sectionAt` and single-letter
   rigid lifts `vertexLift` together with conjugation and commutation identities.

## Main declarations

- `Papers.arxiv_2509_12161.ResidualChain`, `ResidualChain.ofResiduallyFinite`, `Q`, `Extra5`,
  `Letter6`, `AltLetter6`, `HGroup`, `Alphabet`, `letter6ToAlphabet`, `letter6Finset`
- `lambdaAction`, `phiAction`, `psiAction`, `sectionAt`, `vertexLift`,
  `conj_vertexLift_rootedAut`, `conj_vertexLift_of_firstLevelPerm_one`, `vertexLift_comm_of_ne`

## Source correspondence

- `arxiv_v2.tex` (`arXiv:2509.12161v2`):
  - Section 3: `sectionAt`, `vertexLift`.
  - Section 4.1 (`\label{subsec:alphabets}`, `\eqref{eq:defX_n}`, `\eqref{def:phi_k}`):
    `ResidualChain`, `Q`, `Extra5`, `Letter6`, `Alphabet`, `lambdaAction`, `phiAction`, `psiAction`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_12161

public section

open scoped SeqTreeWord

/-! ### 1. Residual Chains, Quotients, and Alphabets -/

/-- A descending residual chain $(N_n)_{n \in \mathbb{N}}$ of finite-index normal subgroups of `G`
with $\bigcap_{n \in \mathbb{N}} N_n = \{1\}$ (indexed from `0 : ℕ`, corresponding to $n + 1$ in the
paper). -/
structure ResidualChain (G : Type*) [Group G] where
  /-- The $n$-th normal finite-index subgroup in the descending chain. -/
  N : ℕ → Subgroup G
  /-- Adjacent monotonicity $N_{n+1} \le N_n$. -/
  antitone' : ∀ n : ℕ, N (n + 1) ≤ N n
  /-- Each subgroup $N_n$ is normal in `G`. -/
  normal' : ∀ n : ℕ, (N n).Normal
  /-- Each subgroup $N_n$ has finite index in `G`. -/
  finiteIndex : ∀ n : ℕ, (N n).FiniteIndex
  /-- Residual triviality $\bigcap_{n \in \mathbb{N}} N_n = \{1\}$. -/
  iInf_eq_bot' : (⨅ n : ℕ, N n) = ⊥

attribute [coe] ResidualChain.N

instance instNormalResidualChain {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    (N.N n).Normal :=
  N.normal' n

instance instFiniteIndexResidualChain {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    (N.N n).FiniteIndex :=
  N.finiteIndex n

/-- Monotonicity $m \le n \implies N_n \le N_m$ along a `ResidualChain`. -/
theorem ResidualChain.antitone {G : Type*} [Group G] (N : ResidualChain G) : Antitone N.N :=
  antitone_nat_of_succ_le N.antitone'

/-- Any element belonging to $N_n$ for all sufficiently large $n$ is trivial. -/
theorem ResidualChain.eq_one_of_forall_ge {G : Type*} [Group G] (N : ResidualChain G) {g : G}
    (m : ℕ) (hg : ∀ n : ℕ, m ≤ n → g ∈ N.N n) : g = 1 := by
  have hall : g ∈ ⨅ n : ℕ, N.N n := Subgroup.mem_iInf.mpr fun n ↦ by
    by_cases hmn : m ≤ n
    · exact hg n hmn
    · exact N.antitone (Nat.le_of_not_ge hmn) (hg m le_rfl)
  rwa [N.iInf_eq_bot', Subgroup.mem_bot] at hall

private def closureBall {G : Type*} [Group G] [DecidableEq G] (S : Finset G) : ℕ → Finset G
  | 0 => insert 1 S
  | n + 1 =>
    let prev := closureBall S n
    prev ∪ prev.image (·⁻¹) ∪ (prev ×ˢ prev).image fun p ↦ p.1 * p.2

private lemma closureBall_mono {G : Type*} [Group G] [DecidableEq G] (S : Finset G) :
    Monotone (closureBall S) := by
  refine monotone_nat_of_le_succ fun n x hx ↦ ?_
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)

private lemma mem_closureBall_of_mem {G : Type*} [Group G] [DecidableEq G] (S : Finset G) {g : G}
    (hg : g ∈ Subgroup.closure (S : Set G)) : ∃ n : ℕ, g ∈ closureBall S n := by
  refine Subgroup.closure_induction (p := fun x _ ↦ ∃ n : ℕ, x ∈ closureBall S n)
    ?_ ?_ ?_ ?_ hg
  · intro x hx
    exact ⟨0, Finset.mem_insert_of_mem hx⟩
  · exact ⟨0, Finset.mem_insert_self 1 S⟩
  · rintro x y _ _ ⟨m, hx⟩ ⟨n, hy⟩
    refine ⟨max m n + 1, Finset.mem_union_right _ ?_⟩
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
      ⟨closureBall_mono S (le_max_left m n) hx, closureBall_mono S (le_max_right m n) hy⟩, rfl⟩
  · rintro x _ ⟨n, hx⟩
    exact ⟨n + 1, Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))⟩

/-- Every finitely generated residually finite group admits a descending `ResidualChain`. -/
noncomputable def ResidualChain.ofResiduallyFinite (G : Type*) [Group G] [Group.FG G]
    [Group.ResiduallyFinite G] : ResidualChain G := by
  classical
  let S : Finset G := (Group.fg_iff'.mp ‹Group.FG G›).choose_spec.choose
  have hS : Subgroup.closure (S : Set G) = ⊤ :=
    (Group.fg_iff'.mp ‹Group.FG G›).choose_spec.choose_spec.2
  let sep : ∀ g : G, g ≠ 1 → FiniteIndexNormalSubgroup G := fun g hg ↦
    Classical.choose (Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.mp
      ‹Group.ResiduallyFinite G› g hg)
  have hsep : ∀ g (hg : g ≠ 1), g ∉ (sep g hg).toSubgroup := fun g hg ↦
    Classical.choose_spec (Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.mp
      ‹Group.ResiduallyFinite G› g hg)
  let N : ℕ → Subgroup G := fun n ↦
    ⨅ g ∈ (closureBall S n).filter (· ≠ 1), if hg : g ≠ 1 then (sep g hg).toSubgroup else ⊤
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · intro n x hx
    simp only [N, Subgroup.mem_iInf, Finset.mem_filter] at hx ⊢
    intro g ⟨hg1, hgne⟩
    exact hx g ⟨closureBall_mono S (Nat.le_succ n) hg1, hgne⟩
  · intro n
    refine Subgroup.normal_iInf_normal fun g ↦ Subgroup.normal_iInf_normal fun _ ↦ ?_
    split_ifs <;> infer_instance
  · intro n
    refine Subgroup.finiteIndex_iInf' _ fun g _ ↦ ?_
    split_ifs <;> infer_instance
  · rw [eq_bot_iff]
    intro g hg
    by_contra hg1
    rw [Subgroup.mem_bot] at hg1
    obtain ⟨n, hn⟩ := mem_closureBall_of_mem S (hS.symm ▸ Subgroup.mem_top g)
    have hmem : g ∈ N n := (Subgroup.mem_iInf.mp hg) n
    simp only [N, Subgroup.mem_iInf, Finset.mem_filter] at hmem
    have hmem' := hmem g ⟨hn, hg1⟩
    rw [dite_eq_left_of_eq_true (eq_true hg1)] at hmem'
    exact hsep g hg1 hmem'

/-- Finite quotient $Q_{n+1} := G / N_n$ at level `n : ℕ`. -/
abbrev Q {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) : Type _ := G ⧸ N.N n

/-- Decidable equality on the finite quotient `Q N n`. -/
noncomputable scoped instance instDecidableEqQ {G : Type*} [Group G] (N : ResidualChain G)
    (n : ℕ) : DecidableEq (Q N n) := by
  classical exact inferInstance

/-- Finiteness instance on the finite quotient `Q N n`. -/
noncomputable scoped instance instFintypeQ {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    Fintype (Q N n) := by
  classical exact Subgroup.fintypeQuotientOfFiniteIndex

/-- The five extra letters $\{x, y, z, p, q\}$ adjoined to each quotient $Q_{n+1}$. -/
inductive Extra5 : Type
  | x | y | z | p | q
  deriving DecidableEq

/-- Canonical equivalence between `Extra5` and `Fin 5`. -/
def extra5EquivFin5 : Extra5 ≃ Fin 5 where
  toFun
    | .x => 0
    | .y => 1
    | .z => 2
    | .p => 3
    | .q => 4
  invFun
    | ⟨0, _⟩ => .x
    | ⟨1, _⟩ => .y
    | ⟨2, _⟩ => .z
    | ⟨3, _⟩ => .p
    | ⟨4, _⟩ => .q
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeExtra5 : Fintype Extra5 :=
  Fintype.ofEquiv (Fin 5) extra5EquivFin5.symm

@[simp]
theorem card_extra5 : Fintype.card Extra5 = 5 := by
  rw [Fintype.card_congr extra5EquivFin5, Fintype.card_fin]

/-- The six distinguished letters $\{x, y, z, o, p, q\}$ supporting the auxiliary alternating group
$A \cong \mathrm{Alt}(6)$. -/
inductive Letter6 : Type
  | x | y | z | o | p | q
  deriving DecidableEq

/-- Canonical equivalence between `Letter6` and `Fin 6`. -/
def letter6EquivFin6 : Letter6 ≃ Fin 6 where
  toFun
    | .x => 0
    | .y => 1
    | .z => 2
    | .o => 3
    | .p => 4
    | .q => 5
  invFun
    | ⟨0, _⟩ => .x
    | ⟨1, _⟩ => .y
    | ⟨2, _⟩ => .z
    | ⟨3, _⟩ => .o
    | ⟨4, _⟩ => .p
    | ⟨5, _⟩ => .q
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeLetter6 : Fintype Letter6 :=
  Fintype.ofEquiv (Fin 6) letter6EquivFin6.symm

@[simp]
theorem card_letter6 : Fintype.card Letter6 = 6 := by
  rw [Fintype.card_congr letter6EquivFin6, Fintype.card_fin]

/-- The alternating group $A := \mathrm{Alt}(\{x, y, z, o, p, q\}) \cong \mathrm{Alt}(6)$. -/
abbrev AltLetter6 : Type := alternatingGroup Letter6

/-- The direct product $H := G \times A$. -/
abbrev HGroup (G : Type*) : Type _ := G × AltLetter6

/-- Level-$(n + 1)$ alphabet $X_{n+1} := Q_{n+1} \sqcup \{x, y, z, p, q\}$. -/
abbrev Alphabet {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) : Type _ :=
  Q N n ⊕ Extra5

theorem card_alphabet_ge_six {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    6 ≤ Fintype.card (Alphabet N n) := by
  have hpos : 0 < Fintype.card (Q N n) := Fintype.card_pos_iff.mpr ⟨1⟩
  rw [Fintype.card_sum, card_extra5]
  omega

theorem two_le_natCard_alphabet {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    2 ≤ Nat.card (Alphabet N n) := by
  rw [Nat.card_eq_fintype_card]
  have := card_alphabet_ge_six N n
  omega

/-- Embedding of `Letter6` into `Alphabet N n` sending `o` to $1 \in Q_{n+1}$ and
$\{x, y, z, p, q\}$ to `Extra5`. -/
def letter6ToAlphabet {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    Letter6 ↪ Alphabet N n where
  toFun
    | .x => Sum.inr .x
    | .y => Sum.inr .y
    | .z => Sum.inr .z
    | .o => Sum.inl 1
    | .p => Sum.inr .p
    | .q => Sum.inr .q
  inj' a b h := by cases a <;> cases b <;> simp_all

@[simp]
theorem letter6ToAlphabet_x {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    letter6ToAlphabet N n .x = Sum.inr .x := by rfl

@[simp]
theorem letter6ToAlphabet_y {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    letter6ToAlphabet N n .y = Sum.inr .y := by rfl

@[simp]
theorem letter6ToAlphabet_z {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    letter6ToAlphabet N n .z = Sum.inr .z := by rfl

@[simp]
theorem letter6ToAlphabet_o {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    letter6ToAlphabet N n .o = Sum.inl 1 := by rfl

@[simp]
theorem letter6ToAlphabet_p {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    letter6ToAlphabet N n .p = Sum.inr .p := by rfl

@[simp]
theorem letter6ToAlphabet_q {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    letter6ToAlphabet N n .q = Sum.inr .q := by rfl

/-- The six-element subset $\{x_{n+1}, y_{n+1}, z_{n+1}, o_{n+1}, p_{n+1}, q_{n+1}\}$ inside
`Alphabet N n`. -/
def letter6Finset {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    Finset (Alphabet N n) :=
  Finset.univ.map (letter6ToAlphabet N n)

@[simp]
theorem mem_letter6Finset_iff {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ)
    (a : Alphabet N n) : a ∈ letter6Finset N n ↔ ∃ l : Letter6, letter6ToAlphabet N n l = a := by
  simp [letter6Finset]

theorem card_letter6Finset {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    (letter6Finset N n).card = 6 := by
  rw [letter6Finset, Finset.card_map, Finset.card_univ, card_letter6]

/-! ### 2. Level Actions $\lambda_n$, $\varphi_n$, and $\psi_n$ -/

/-- Left-coset permutation action $\lambda_{n+1} : G \to \mathrm{Sym}(Q_{n+1})$. -/
def lambdaAction {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    G →* Equiv.Perm (Q N n) :=
  (MulAction.toPermHom (Q N n) (Q N n)).comp (QuotientGroup.mk' (N.N n))

theorem lambdaAction_def {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    lambdaAction N n = (MulAction.toPermHom (Q N n) (Q N n)).comp (QuotientGroup.mk' (N.N n)) := by
  rfl

@[simp]
theorem lambdaAction_apply {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ)
    (g : G) (q : Q N n) : lambdaAction N n g q = (g : Q N n) * q := by
  rfl

theorem lambdaAction_eq_one_iff {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) (g : G) :
    lambdaAction N n g = 1 ↔ g ∈ N.N n := by
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h (1 : Q N n)
    simp only [lambdaAction_apply, Equiv.Perm.coe_one, id_eq, mul_one] at h1
    exact (QuotientGroup.eq_one_iff g).mp h1
  · intro hg
    ext q
    simp only [lambdaAction_apply, Equiv.Perm.coe_one, id_eq]
    rw [(QuotientGroup.eq_one_iff g).mpr hg, one_mul]

theorem lambdaAction_transitive {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ)
    (q₁ q₂ : Q N n) : ∃ g : G, lambdaAction N n g q₁ = q₂ := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (q₂ * q₁⁻¹)
  refine ⟨g, ?_⟩
  change (QuotientGroup.mk g : Q N n) * q₁ = q₂
  rw [hg, mul_assoc, inv_mul_cancel, mul_one]

private def pqFlipHom : ℤˣ →* Equiv.Perm Extra5 where
  toFun s := if s = 1 then 1 else Equiv.swap .p .q
  map_one' := by simp
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
    · simp
    · simp
    · simp
    · ext e; simp

private lemma sign_pqFlipHom (s : ℤˣ) : Equiv.Perm.sign (pqFlipHom s) = s := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [pqFlipHom]
  · have hne : (Extra5.p : Extra5) ≠ Extra5.q := by decide
    simp [pqFlipHom, Equiv.Perm.sign_swap hne]

private noncomputable def phiPermHom {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    G →* Equiv.Perm (Alphabet N n) where
  toFun g := Equiv.Perm.sumCongr (lambdaAction N n g)
    (pqFlipHom (Equiv.Perm.sign (lambdaAction N n g)))
  map_one' := by simp
  map_mul' g₁ g₂ := by
    simp only [map_mul, Equiv.Perm.sumCongr_mul]

/-- Even permutation action $\varphi_{n+1} : G \to \mathrm{Alt}(X_{n+1})$, acting on $Q_{n+1}$ by
left multiplication and conditionally swapping $\{p_{n+1}, q_{n+1}\}$ to maintain even parity. -/
noncomputable def phiAction {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    G →* alternatingGroup (Alphabet N n) :=
  MonoidHom.codRestrict (phiPermHom N n) (alternatingGroup (Alphabet N n)) fun g ↦ by
    rw [Equiv.Perm.mem_alternatingGroup]
    change Equiv.Perm.sign (Equiv.Perm.sumCongr (lambdaAction N n g)
      (pqFlipHom (Equiv.Perm.sign (lambdaAction N n g)))) = 1
    rw [Equiv.Perm.sign_sumCongr, sign_pqFlipHom, Int.units_mul_self]

@[simp]
theorem phiAction_apply_inl {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ)
    (g : G) (q : Q N n) :
    (phiAction N n g : Equiv.Perm (Alphabet N n)) (Sum.inl q) = Sum.inl ((g : Q N n) * q) := by
  rfl

private lemma phiAction_apply_inr {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ)
    (g : G) (e : Extra5) :
    (phiAction N n g : Equiv.Perm (Alphabet N n)) (Sum.inr e) =
      Sum.inr (pqFlipHom (Equiv.Perm.sign (lambdaAction N n g)) e) := by
  rfl

@[simp]
theorem phiAction_apply_x {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) (g : G) :
    (phiAction N n g : Equiv.Perm (Alphabet N n)) (Sum.inr .x) = Sum.inr .x := by
  rw [phiAction_apply_inr]; congr 1
  rcases Int.units_eq_one_or (Equiv.Perm.sign (lambdaAction N n g)) with hs | hs <;>
    simp [pqFlipHom, hs,
      Equiv.swap_apply_of_ne_of_ne (by decide : Extra5.x ≠ .p) (by decide : Extra5.x ≠ .q)]

@[simp]
theorem phiAction_apply_y {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) (g : G) :
    (phiAction N n g : Equiv.Perm (Alphabet N n)) (Sum.inr .y) = Sum.inr .y := by
  rw [phiAction_apply_inr]; congr 1
  rcases Int.units_eq_one_or (Equiv.Perm.sign (lambdaAction N n g)) with hs | hs <;>
    simp [pqFlipHom, hs,
      Equiv.swap_apply_of_ne_of_ne (by decide : Extra5.y ≠ .p) (by decide : Extra5.y ≠ .q)]

@[simp]
theorem phiAction_apply_z {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) (g : G) :
    (phiAction N n g : Equiv.Perm (Alphabet N n)) (Sum.inr .z) = Sum.inr .z := by
  rw [phiAction_apply_inr]; congr 1
  rcases Int.units_eq_one_or (Equiv.Perm.sign (lambdaAction N n g)) with hs | hs <;>
    simp [pqFlipHom, hs,
      Equiv.swap_apply_of_ne_of_ne (by decide : Extra5.z ≠ .p) (by decide : Extra5.z ≠ .q)]

theorem phiAction_eq_one_iff {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) (g : G) :
    phiAction N n g = 1 ↔ g ∈ N.N n := by
  rw [← lambdaAction_eq_one_iff N n g]
  constructor
  · intro h
    ext q
    have hq := DFunLike.congr_fun (congrArg Subtype.val h) (Sum.inl q)
    simp only [phiAction_apply_inl, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq,
      Sum.inl.injEq] at hq
    simpa [lambdaAction_apply] using hq
  · intro h
    ext a
    change (phiPermHom N n g) a = a
    dsimp [phiPermHom]
    rw [h]
    simp

private noncomputable def letter6EquivFinset {G : Type*} [Group G] (N : ResidualChain G)
    (n : ℕ) : Letter6 ≃ letter6Finset N n where
  toFun l := ⟨letter6ToAlphabet N n l,
    Finset.mem_map.mpr ⟨l, Finset.mem_univ l, rfl⟩⟩
  invFun a := (Finset.mem_map.mp a.2).choose
  left_inv l := by
    have hspec := (Finset.mem_map.mp
      (Finset.mem_map.mpr ⟨l, Finset.mem_univ l, rfl⟩ :
        letter6ToAlphabet N n l ∈ letter6Finset N n)).choose_spec.2
    exact (letter6ToAlphabet N n).injective hspec
  right_inv a := by
    ext
    exact (Finset.mem_map.mp a.2).choose_spec.2

private noncomputable def letter6AltEquiv {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    AltLetter6 ≃* alternatingGroup (letter6Finset N n) := by
  let e := letter6EquivFinset N n
  refine
    { toFun := fun σ ↦ ⟨e.permCongr σ.1, ?_⟩
      invFun := fun τ ↦ ⟨e.permCongr.symm τ.1, ?_⟩
      left_inv := fun σ ↦ Subtype.ext (e.permCongr.left_inv σ.1)
      right_inv := fun τ ↦ Subtype.ext (e.permCongr.right_inv τ.1)
      map_mul' := fun σ₁ σ₂ ↦ Subtype.ext (e.permCongrHom.map_mul σ₁.1 σ₂.1) }
  · rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
    exact Equiv.Perm.mem_alternatingGroup.mp σ.2
  · rw [Equiv.Perm.mem_alternatingGroup, Equiv.permCongr_symm,
      Equiv.Perm.sign_permCongr]
    exact Equiv.Perm.mem_alternatingGroup.mp τ.2

/-- Canonical embedding $\psi_{n+1} : A \hookrightarrow \mathrm{Alt}(X_{n+1})$ acting on
$\{x_{n+1}, y_{n+1}, z_{n+1}, o_{n+1}, p_{n+1}, q_{n+1}\}$ and fixing all other letters. -/
noncomputable def psiAction {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    AltLetter6 →* alternatingGroup (Alphabet N n) :=
  (alternatingGroup.ofSubtype (letter6Finset N n)).comp (letter6AltEquiv N n).toMonoidHom

theorem psiAction_injective {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    Function.Injective (psiAction N n) :=
  (alternatingGroup.ofSubtype_injective).comp (letter6AltEquiv N n).injective

theorem psiAction_range {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) :
    (psiAction N n).range = (alternatingGroup.ofSubtype (letter6Finset N n)).range := by
  ext x
  simp only [psiAction, MonoidHom.mem_range, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.comp_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨_, ha⟩,
    fun ⟨b, hb⟩ ↦ ⟨(letter6AltEquiv N n).symm b, by simpa using hb⟩⟩

@[simp]
theorem psiAction_apply_letter6 {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ)
    (σ : AltLetter6) (l : Letter6) :
    (psiAction N n σ : Equiv.Perm (Alphabet N n)) (letter6ToAlphabet N n l) =
      letter6ToAlphabet N n ((σ : Equiv.Perm Letter6) l) := by
  change (alternatingGroup.ofSubtype (letter6Finset N n) (letter6AltEquiv N n σ) :
    Equiv.Perm (Alphabet N n)) ((letter6EquivFinset N n l : letter6Finset N n) : Alphabet N n) = _
  rw [alternatingGroup.coe_ofSubtype, Equiv.Perm.ofSubtype_apply_coe]
  change ((letter6EquivFinset N n).permCongr σ.1 (letter6EquivFinset N n l) : Alphabet N n) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem psiAction_apply_of_notMem {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ)
    (σ : AltLetter6) {a : Alphabet N n} (ha : a ∉ letter6Finset N n) :
    (psiAction N n σ : Equiv.Perm (Alphabet N n)) a = a := by
  change (alternatingGroup.ofSubtype (letter6Finset N n) (letter6AltEquiv N n σ) :
    Equiv.Perm (Alphabet N n)) a = a
  rw [alternatingGroup.coe_ofSubtype]
  exact Equiv.Perm.ofSubtype_apply_of_not_mem _ ha

/-! ### 3. Tree Automorphisms $\widetilde{h}^{[\ell]}$, Sections, Lifts, and $\Gamma_\ell$ -/

/-- Shifted single-letter section $(\gamma)_d \in \mathrm{Aut}(\mathcal{T}_X^{[\ell + 1]})$ of
$\gamma \in \mathrm{Aut}(\mathcal{T}_X^{[\ell]})$ at $d \in X_{\ell+1}$. -/
noncomputable def sectionAt {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (γ : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)) (d : Alphabet N ℓ) :
    SeqTreeAut (SeqTreeShift (Alphabet N) (ℓ + 1)) :=
  SeqTreeAut.shiftAddMulEquiv ℓ 1 (γ.restrictLetter d)

theorem sectionAt_def {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (γ : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)) (d : Alphabet N ℓ) :
    sectionAt N ℓ γ d = SeqTreeAut.shiftAddMulEquiv ℓ 1 (γ.restrictLetter d) := by
  rfl

@[simp]
theorem sectionAt_one {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (d : Alphabet N ℓ) :
    sectionAt N ℓ (1 : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)) d = 1 := by
  simp [sectionAt, SeqTreeAut.one_restrictLetter]

theorem sectionAt_mul {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (γ₁ γ₂ : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)) (d : Alphabet N ℓ) :
    sectionAt N ℓ (γ₁ * γ₂) d =
      sectionAt N ℓ γ₁ (γ₂.firstLevelPerm d) * sectionAt N ℓ γ₂ d := by
  simp [sectionAt, SeqTreeAut.restrictLetter_mul]

theorem sectionAt_inv {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (γ : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)) (d : Alphabet N ℓ) :
    sectionAt N ℓ γ⁻¹ d = (sectionAt N ℓ γ (γ⁻¹.firstLevelPerm d))⁻¹ := by
  simp [sectionAt, SeqTreeAut.restrictLetter_inv]

@[simp]
theorem sectionAt_rootedAut {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (σ : Equiv.Perm (Alphabet N ℓ)) (d : Alphabet N ℓ) :
    sectionAt N ℓ (SeqTreeAut.rootedAut σ) d = 1 := by
  simp [sectionAt, SeqTreeAut.restrictLetter_rootedAut]

/-- Shifted single-letter rigid lift $d\gamma \in \mathrm{Aut}(\mathcal{T}_X^{[\ell]})$ of
$\gamma \in \mathrm{Aut}(\mathcal{T}_X^{[\ell + 1]})$ under $d \in X_{\ell + 1}$. -/
noncomputable def vertexLift {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (d : Alphabet N ℓ) :
    SeqTreeAut (SeqTreeShift (Alphabet N) (ℓ + 1)) →*
      SeqTreeAut (SeqTreeShift (Alphabet N) ℓ) :=
  (SeqTreeAut.rigidLiftLetter (X := SeqTreeShift (Alphabet N) ℓ) d).comp
    (SeqTreeAut.shiftAddMulEquiv ℓ 1).symm.toMonoidHom

theorem vertexLift_def {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) (d : Alphabet N ℓ) :
    vertexLift N ℓ d =
      (SeqTreeAut.rigidLiftLetter (X := SeqTreeShift (Alphabet N) ℓ) d).comp
        (SeqTreeAut.shiftAddMulEquiv ℓ 1).symm.toMonoidHom := by
  rfl

@[simp]
theorem firstLevelPerm_vertexLift {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (d : Alphabet N ℓ) (γ : SeqTreeAut (SeqTreeShift (Alphabet N) (ℓ + 1))) :
    (vertexLift N ℓ d γ).firstLevelPerm = 1 :=
  SeqTreeAut.firstLevelPerm_rigidLiftLetter (X := SeqTreeShift (Alphabet N) ℓ) d _

@[simp]
theorem sectionAt_vertexLift_self {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (d : Alphabet N ℓ) (γ : SeqTreeAut (SeqTreeShift (Alphabet N) (ℓ + 1))) :
    sectionAt N ℓ (vertexLift N ℓ d γ) d = γ := by
  simp [sectionAt, vertexLift, SeqTreeAut.restrictLetter_rigidLiftLetter_self]

@[simp]
theorem sectionAt_vertexLift_of_ne {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    {d d' : Alphabet N ℓ} (hne : d' ≠ d)
    (γ : SeqTreeAut (SeqTreeShift (Alphabet N) (ℓ + 1))) :
    sectionAt N ℓ (vertexLift N ℓ d γ) d' = 1 := by
  have hne' : (d' : SeqTreeShift (Alphabet N) ℓ 0) ≠ d := hne
  simp [sectionAt, vertexLift,
    SeqTreeAut.restrictLetter_rigidLiftLetter_of_ne (X := SeqTreeShift (Alphabet N) ℓ) hne']

theorem vertexLift_injective {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (d : Alphabet N ℓ) : Function.Injective (vertexLift N ℓ d) := by
  intro γ₁ γ₂ h
  have h1 := congrArg (fun g ↦ sectionAt N ℓ g d) h
  simpa using h1

theorem eq_of_firstLevelPerm_eq_of_sectionAt_eq {G : Type*} [Group G] (N : ResidualChain G)
    (ℓ : ℕ) {γ₁ γ₂ : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)}
    (h1 : γ₁.firstLevelPerm = γ₂.firstLevelPerm)
    (hsec : ∀ d : Alphabet N ℓ, sectionAt N ℓ γ₁ d = sectionAt N ℓ γ₂ d) :
    γ₁ = γ₂ := by
  rw [← SeqTreeAut.wreathMk_firstLevelPerm_restrictLetter γ₁,
    ← SeqTreeAut.wreathMk_firstLevelPerm_restrictLetter γ₂, h1]
  congr 1
  funext d
  exact (SeqTreeAut.shiftAddMulEquiv ℓ 1).injective (hsec d)

theorem conj_vertexLift_rootedAut {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (σ : Equiv.Perm (Alphabet N ℓ)) (d : Alphabet N ℓ)
    (γ : SeqTreeAut (SeqTreeShift (Alphabet N) (ℓ + 1))) :
    SeqTreeAut.rootedAut σ * vertexLift N ℓ d γ * (SeqTreeAut.rootedAut σ)⁻¹ =
      vertexLift N ℓ (σ d) γ := by
  refine eq_of_firstLevelPerm_eq_of_sectionAt_eq N ℓ ?_ fun d' ↦ ?_
  · simp [SeqTreeAut.firstLevelPerm_mul, SeqTreeAut.firstLevelPerm_inv,
      SeqTreeAut.firstLevelPerm_rootedAut]
  · simp only [sectionAt_mul, sectionAt_inv, sectionAt_rootedAut, one_mul,
      SeqTreeAut.firstLevelPerm_inv, SeqTreeAut.firstLevelPerm_rootedAut]
    by_cases hd : σ⁻¹ d' = d
    · have hd' : d' = σ d := ((Equiv.eq_symm_apply σ).mp hd.symm).symm
      subst hd'
      simp
    · have hd1 : σ⁻¹ d' ≠ d := hd
      have hd' : d' ≠ σ d := fun h ↦ hd (by subst h; simp)
      rw [sectionAt_vertexLift_of_ne N ℓ hd1, sectionAt_vertexLift_of_ne N ℓ hd']
      simp

theorem conj_vertexLift_of_firstLevelPerm_one {G : Type*} [Group G] (N : ResidualChain G)
    (ℓ : ℕ) {g : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)} (hg : g.firstLevelPerm = 1)
    (d : Alphabet N ℓ) (γ : SeqTreeAut (SeqTreeShift (Alphabet N) (ℓ + 1))) :
    g * vertexLift N ℓ d γ * g⁻¹ =
      vertexLift N ℓ d (sectionAt N ℓ g d * γ * (sectionAt N ℓ g d)⁻¹) := by
  refine eq_of_firstLevelPerm_eq_of_sectionAt_eq N ℓ ?_ fun d' ↦ ?_
  · simp [SeqTreeAut.firstLevelPerm_mul, SeqTreeAut.firstLevelPerm_inv, hg]
  · simp only [sectionAt_mul, sectionAt_inv, SeqTreeAut.firstLevelPerm_inv,
      firstLevelPerm_vertexLift, hg, inv_one, Equiv.Perm.coe_one, id_eq]
    by_cases hd : d' = d
    · subst hd
      rw [sectionAt_vertexLift_self, sectionAt_vertexLift_self, mul_assoc]
    · rw [sectionAt_vertexLift_of_ne N ℓ hd, sectionAt_vertexLift_of_ne N ℓ hd, mul_one,
        mul_inv_cancel]

theorem sectionAt_eq_shiftAddMulEquiv_restrictLetter {G : Type*} [Group G]
    (N : ResidualChain G) (ℓ : ℕ) (γ : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ))
    (d : Alphabet N ℓ) :
    sectionAt N ℓ γ d = SeqTreeAut.shiftAddMulEquiv ℓ 1 (γ.restrictLetter d) := by
  rfl

theorem vertexLift_apply_eq_rigidLiftLetter {G : Type*} [Group G]
    (N : ResidualChain G) (ℓ : ℕ) (d : Alphabet N ℓ)
    (γ : SeqTreeAut (SeqTreeShift (Alphabet N) (ℓ + 1))) :
    vertexLift N ℓ d γ =
      SeqTreeAut.rigidLiftLetter (X := SeqTreeShift (Alphabet N) ℓ) d
        ((SeqTreeAut.shiftAddMulEquiv ℓ 1).symm γ) := by
  rfl

theorem vertexLift_comm_of_ne {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    {d₁ d₂ : Alphabet N ℓ} (hne : d₁ ≠ d₂)
    (γ₁ γ₂ : SeqTreeAut (SeqTreeShift (Alphabet N) (ℓ + 1))) :
    Commute (vertexLift N ℓ d₁ γ₁) (vertexLift N ℓ d₂ γ₂) := by
  refine eq_of_firstLevelPerm_eq_of_sectionAt_eq N ℓ (by simp) fun d ↦ ?_
  simp only [sectionAt_mul, firstLevelPerm_vertexLift, Equiv.Perm.coe_one, id_eq]
  by_cases h1 : d = d₁
  · subst h1
    rw [sectionAt_vertexLift_self, sectionAt_vertexLift_of_ne N ℓ hne, mul_one, one_mul]
  · rw [sectionAt_vertexLift_of_ne N ℓ h1, mul_one, one_mul]

end

end Papers.arxiv_2509_12161
