module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar Rahmatullaev, Akbarkhuja
   Tukhtabaev, "Gibbs measure for mixed spins and mixed types model", arXiv:2511.01507,
   https://arxiv.org/abs/2511.01507. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01507.CayleyGibbs

/-!
# External-Field Specialization Remarks for the $(2, q)$-Ising-Potts Hamiltonian

Formalization of Remark `comp1`, items (3) and (4) from Section 2.2 of M. Rahmatullaev and
A. Tukhtabaev, *"Gibbs measure for mixed spins and mixed types model"*, `arXiv:2511.01507v1`,
formalized under standard Lean axioms.

## Main declarations

* Ising external-field substitution (Remark `comp1` item (4)):
  `isingExtFieldSubstHamiltonian`, `sum_edgeFinsetInBall_add_eq`,
  `isingExtFieldSubstHamiltonian_eq_isingHamiltonian`, `counterexample_comp1_ising_extField`.
* Potts external-field substitutions (Remark `comp1` item (3)):
  `pottsExtFieldPrintedSubst`, `pottsExtFieldCorrectedSubst`, `pottsHamiltonianWithField`,
  `pottsExtFieldPrintedSubst_alpha_zero`, `pottsExtFieldCorrectedSubst_eq_pair`,
  `counterexample_comp1_potts_extField`.

## Source correspondence

`Ising-Potts.tex` (`arXiv:2511.01507` v1, lines 196–203):
Remark 1, items (3) and (4).
-/

public section

namespace Papers.arxiv_2511_01507

open Finset ProbabilityTheory SimpleGraph
open scoped BigOperators

section ExternalFieldRemarks

private lemma sum_edgeFinsetInBall_add_succ (k : ℕ) (f : RegularTreeVertex (k + 1) → ℝ) :
    ∀ n : ℕ, (∑ e ∈ edgeFinsetInBall (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
        (n + 1), Sym2.lift ⟨fun x y ↦ f x + f y, fun _ _ ↦ add_comm _ _⟩ e) =
      ((k : ℝ) + 1) * ∑ x ∈ ballFinset (isTree_regularTreeGraph (k + 1))
          (regularTreeRoot (k + 1)) n, f x +
        ∑ y ∈ shellFinset (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1)) (n + 1), f y
  | 0 => by
    rw [sum_edgeFinsetInBall_eq_add (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
        (by omega), edgeFinsetInBall_zero, Finset.sum_empty, zero_add, shellFinset_zero,
      Finset.sum_singleton, ballFinset_zero, Finset.sum_singleton]
    have hW1 : shellFinset (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1)) 1 =
        directSuccessors (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
          (regularTreeRoot (k + 1)) := by
      ext y; rw [mem_shellFinset_iff, mem_directSuccessors_iff_dist, SimpleGraph.dist_self,
        zero_add, ← dist_eq_one_iff_adj]
      exact and_self_iff.symm
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      card_directSuccessors_regularTreeRoot, hW1]
    push_cast; ring
  | m + 1 => by
    let hT := isTree_regularTreeGraph (k + 1); let r := regularTreeRoot (k + 1)
    have ih := sum_edgeFinsetInBall_add_succ k f m
    rw [sum_edgeFinsetInBall_eq_add (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
        (by omega), Nat.add_sub_cancel, ih]
    have hsplit : (∑ x ∈ shellFinset hT r (m + 1),
        ∑ y ∈ directSuccessors hT r x, (f x + f y)) =
        (k : ℝ) * ∑ x ∈ shellFinset hT r (m + 1), f x +
          ∑ y ∈ shellFinset hT r (m + 2), f y := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · have hx : ∀ x ∈ shellFinset hT r (m + 1),
            (∑ _y ∈ directSuccessors hT r x, f x) = (k : ℝ) * f x := fun x hx ↦ by
          have hne : x ≠ r := by
            rintro rfl
            rw [mem_shellFinset_iff, SimpleGraph.dist_self] at hx
            omega
          rw [Finset.sum_const, card_directSuccessors_of_ne_root k hne, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hx, ← Finset.mul_sum]
      · have hsh2 := shellFinset_eq_biUnion_directSuccessors hT r (n := m + 2) (by omega)
        rw [hsh2, show m + 2 - 1 = m + 1 by omega]
        symm
        convert Finset.sum_biUnion (fun _ _ _ _ hne ↦ disjoint_directSuccessors hT r hne)
    dsimp only [hT, r] at hsplit
    rw [hsplit, ballFinset_eq_disjUnion (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
        (by omega : 1 ≤ m + 1), Finset.sum_disjUnion, Nat.add_sub_cancel]
    ring

/-- Sum of `f x + f y` over edges in $L_n$ on `regularTreeGraph (k + 1)`: every interior vertex
in $V_{n-1}$ appears `k + 1` times and every boundary vertex in $W_n$ appears `1` time ($n \ge 1$).
-/
theorem sum_edgeFinsetInBall_add_eq (k n : ℕ) (hn : 1 ≤ n) (f : RegularTreeVertex (k + 1) → ℝ) :
    (∑ e ∈ edgeFinsetInBall (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1)) n,
        Sym2.lift ⟨fun x y ↦ f x + f y, fun _ _ ↦ add_comm _ _⟩ e) =
      ((k : ℝ) + 1) * ∑ x ∈ ballFinset (isTree_regularTreeGraph (k + 1))
          (regularTreeRoot (k + 1)) (n - 1), f x +
        ∑ y ∈ shellFinset (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1)) n, f y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact sum_edgeFinsetInBall_add_succ k f m

/-- Formal substitution of $J_I(x, y) = J_{I,0} + \frac{\alpha}{k+1}(\sigma(x) + \sigma(y))$ and
$J_P = 0$ into `isingPottsHamiltonian` (Remark `comp1` item (4)). -/
@[expose] noncomputable def isingExtFieldSubstHamiltonian {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) {q : ℕ} [NeZero q] (k : ℕ) (J_I₀ α : ℝ)
    (n : ℕ) (σ : ballFinset hG x₀ n → Bool × Fin q) : ℝ :=
  -α * ∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦
      (J_I₀ + α / ((k : ℝ) + 1) *
        (isingSpin (extendConfig _ σ x).1 + isingSpin (extendConfig _ σ y).1)) *
        isingSpin (extendConfig _ σ x).1 * isingSpin (extendConfig _ σ y).1,
    fun x y ↦ by ring⟩ e

/-- Definitional unfolding of `isingExtFieldSubstHamiltonian`. -/
theorem isingExtFieldSubstHamiltonian_def {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) {q : ℕ} [NeZero q] (k : ℕ) (J_I₀ α : ℝ)
    (n : ℕ) (σ : ballFinset hG x₀ n → Bool × Fin q) :
    isingExtFieldSubstHamiltonian hG x₀ k J_I₀ α n σ =
      -α * ∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦
          (J_I₀ + α / ((k : ℝ) + 1) *
            (isingSpin (extendConfig _ σ x).1 + isingSpin (extendConfig _ σ y).1)) *
            isingSpin (extendConfig _ σ x).1 * isingSpin (extendConfig _ σ y).1,
        fun x y ↦ by ring⟩ e := rfl

/-- Exact Ising representation of Remark `comp1` item (4) on `regularTreeGraph (k + 1)` ($n \ge 1$):
`isingExtFieldSubstHamiltonian` equals `isingHamiltonian` with coupling $\alpha J_{I,0}$ and
inhomogeneous external field $\alpha^2$ on interior vertices $V_{n-1}$ and $\alpha^2 / (k + 1)$
on boundary vertices $W_n$. -/
theorem isingExtFieldSubstHamiltonian_eq_isingHamiltonian {q : ℕ} [NeZero q] (k : ℕ) (J_I₀ α : ℝ)
    {n : ℕ} (hn : 1 ≤ n)
    (σ : ballFinset (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1)) n → Bool × Fin q) :
    let hT := isTree_regularTreeGraph (k + 1)
    let r := regularTreeRoot (k + 1)
    let _ : Fintype (ballFinset hT r n) := inferInstance
    let J_adj : Matrix (ballFinset hT r n) (ballFinset hT r n) ℝ := Matrix.of fun u v ↦
      @ite _ ((regularTreeGraph (k + 1)).Adj u.1 v.1) (Classical.propDecidable _) (α * J_I₀) 0
    let hField : ballFinset hT r n → ℝ := fun u ↦
      if u.1 ∈ ballFinset hT r (n - 1) then α ^ 2 else α ^ 2 / ((k : ℝ) + 1)
    isingExtFieldSubstHamiltonian hT r k J_I₀ α n σ =
      ProbabilityTheory.isingHamiltonian J_adj hField (fun u ↦ (σ u).1) := by
  classical
  let hT := isTree_regularTreeGraph (k + 1); let r := regularTreeRoot (k + 1)
  let σV := extendConfig (ballFinset hT r n) σ
  let f : RegularTreeVertex (k + 1) → ℝ := fun x ↦ isingSpin (σV x).1
  have hterm : ∀ x y : RegularTreeVertex (k + 1),
      (J_I₀ + α / ((k : ℝ) + 1) * (f x + f y)) * f x * f y =
        J_I₀ * f x * f y + (α / ((k : ℝ) + 1)) * (f x + f y) := fun x y ↦ by
    have hsqx : f x * f x = 1 := by simpa only [f, sq] using isingSpin_sq (σV x).1
    have hsqy : f y * f y = 1 := by simpa only [f, sq] using isingSpin_sq (σV y).1
    calc (J_I₀ + α / ((k : ℝ) + 1) * (f x + f y)) * f x * f y
        = J_I₀ * f x * f y + (α / ((k : ℝ) + 1)) * ((f x * f x) * f y + (f y * f y) * f x) := by
            ring
      _ = J_I₀ * f x * f y + (α / ((k : ℝ) + 1)) * (f x + f y) := by rw [hsqx, hsqy]; ring
  have hsplit_e : (∑ e ∈ edgeFinsetInBall hT r n, Sym2.lift ⟨fun x y ↦
        (J_I₀ + α / ((k : ℝ) + 1) * (f x + f y)) * f x * f y, fun x y ↦ by ring⟩ e) =
      (∑ e ∈ edgeFinsetInBall hT r n, Sym2.lift ⟨fun x y ↦ J_I₀ * f x * f y,
          symm_ising_prod (fun _ _ ↦ J_I₀) (fun _ _ ↦ rfl) _⟩ e) +
        (α / ((k : ℝ) + 1)) * ∑ e ∈ edgeFinsetInBall hT r n,
          Sym2.lift ⟨fun x y ↦ f x + f y, fun _ _ ↦ add_comm _ _⟩ e := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by
      induction e using Sym2.ind with | _ x y => simp only [Sym2.lift_mk]; exact hterm x y
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hlin : -α * ((α / ((k : ℝ) + 1)) * ∑ e ∈ edgeFinsetInBall hT r n,
        Sym2.lift ⟨fun x y ↦ f x + f y, fun _ _ ↦ add_comm _ _⟩ e) =
      -(∑ u : ballFinset hT r n,
        (if u.1 ∈ ballFinset hT r (n - 1) then α ^ 2 else α ^ 2 / ((k : ℝ) + 1)) *
          isingSpin (σ u).1) := by
    rw [sum_edgeFinsetInBall_add_eq k n hn f]
    have hV : (∑ u : ballFinset hT r n,
          (if u.1 ∈ ballFinset hT r (n - 1) then α ^ 2 else α ^ 2 / ((k : ℝ) + 1)) *
            isingSpin (σ u).1) =
        α ^ 2 * (∑ x ∈ ballFinset hT r (n - 1), f x) +
          (α ^ 2 / ((k : ℝ) + 1)) * (∑ y ∈ shellFinset hT r n, f y) := by
      have hcoe : (∑ u : ballFinset hT r n,
            (if u.1 ∈ ballFinset hT r (n - 1) then α ^ 2 else α ^ 2 / ((k : ℝ) + 1)) *
              isingSpin (σ u).1) =
          ∑ u ∈ ballFinset hT r n,
            (if u ∈ ballFinset hT r (n - 1) then α ^ 2 * f u
              else α ^ 2 / ((k : ℝ) + 1) * f u) := by
        rw [← Finset.sum_coe_sort (ballFinset hT r n)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [f, σV, extendConfig_of_mem _ u.2]; split_ifs <;> ring
      rw [hcoe, ballFinset_eq_disjUnion hT r hn, Finset.sum_disjUnion]
      have h1 : (∑ u ∈ ballFinset hT r (n - 1),
            if u ∈ ballFinset hT r (n - 1) then α ^ 2 * f u else α ^ 2 / ((k : ℝ) + 1) * f u) =
          α ^ 2 * ∑ x ∈ ballFinset hT r (n - 1), f x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u hu ↦ by simp only [hu, ite_true]
      have h2 : (∑ u ∈ shellFinset hT r n,
            if u ∈ ballFinset hT r (n - 1) then α ^ 2 * f u else α ^ 2 / ((k : ℝ) + 1) * f u) =
          (α ^ 2 / ((k : ℝ) + 1)) * ∑ y ∈ shellFinset hT r n, f y := by
        have hdisj := disjoint_ballFinset_shellFinset hT r hn
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u hu ↦ by
          simp only [Finset.disjoint_right.mp hdisj hu, ite_false]
      rw [h1, h2]
    rw [hV]; field_simp [hk1]; ring
  have hising := isingPottsHamiltonian_J_P_zero_eq_isingHamiltonian hT r (fun _ _ ↦ J_I₀)
    (fun _ _ ↦ rfl) α n σ
  rw [isingPottsHamiltonian_J_P_zero] at hising
  dsimp only
  rw [isingExtFieldSubstHamiltonian_def]
  change -α * (∑ e ∈ edgeFinsetInBall hT r n, Sym2.lift ⟨fun x y ↦
      (J_I₀ + α / ((k : ℝ) + 1) * (f x + f y)) * f x * f y, _⟩ e) = _
  rw [hsplit_e, mul_add, hlin, show -α * ∑ e ∈ edgeFinsetInBall hT r n,
      Sym2.lift ⟨fun x y ↦ J_I₀ * f x * f y, symm_ising_prod (fun _ _ ↦ J_I₀)
        (fun _ _ ↦ rfl) _⟩ e = ProbabilityTheory.isingHamiltonian
      (Matrix.of fun u v ↦ @ite _ ((regularTreeGraph (k + 1)).Adj u.1 v.1)
        (Classical.propDecidable _) (α * J_I₀) 0) 0 (fun u ↦ (σ u).1) from hising]
  simp only [ProbabilityTheory.isingHamiltonian_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    sub_zero]; ring

/-- Counterexample for Remark `comp1` item (4):
1. At $n = 0$ (and at $\alpha = 0$ for any $n$), the external field vanishes identically.
2. On $V_1$ ($k = 2, q = 3, J_{I,0} = 1$), for every $\alpha \ne 0$ (including both $\alpha = 1$ and
   $\alpha = 1/2$), no uniform-field Ising Hamiltonian with coupling $J'$ and external field $h'$
   matches `isingExtFieldSubstHamiltonian`, even up to an arbitrary additive constant
   $C \in \mathbb{R}$, because interior and boundary vertices receive distinct field weights
   $\alpha^2$ vs $\alpha^2 / (k + 1)$. -/
theorem counterexample_comp1_ising_extField :
    (∀ (k : ℕ) (J_I₀ α : ℝ) (σ : ballFinset (isTree_regularTreeGraph (k + 1))
        (regularTreeRoot (k + 1)) 0 → Bool × Fin 3),
      isingExtFieldSubstHamiltonian (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
        k J_I₀ α 0 σ = 0) ∧
    (∀ (n : ℕ) (J_I₀ : ℝ) (σ : ballFinset (isTree_regularTreeGraph 3) (regularTreeRoot 3) n →
        Bool × Fin 3),
      isingExtFieldSubstHamiltonian (isTree_regularTreeGraph 3) (regularTreeRoot 3)
        2 J_I₀ 0 n σ = 0) ∧
    (∀ α : ℝ, α ≠ 0 → ¬ ∃ J' h₀ C : ℝ, ∀ σ : ballFinset (isTree_regularTreeGraph 3)
        (regularTreeRoot 3) 1 → Bool × Fin 3,
      let hT := isTree_regularTreeGraph 3
      let r := regularTreeRoot 3
      let _ : Fintype (ballFinset hT r 1) := inferInstance
      let J_adj : Matrix (ballFinset hT r 1) (ballFinset hT r 1) ℝ :=
        Matrix.of fun u v ↦
          @ite _ ((regularTreeGraph 3).Adj u.1 v.1) (Classical.propDecidable _) J' 0
      isingExtFieldSubstHamiltonian hT r 2 1 α 1 σ =
        ProbabilityTheory.isingHamiltonian J_adj (fun _ ↦ h₀) (fun u ↦ (σ u).1) + C) := by
  classical
  refine ⟨fun k J_I₀ α σ ↦ by
      rw [isingExtFieldSubstHamiltonian_def, edgeFinsetInBall_zero, Finset.sum_empty, mul_zero],
    fun n J_I₀ σ ↦ by rw [isingExtFieldSubstHamiltonian_def, neg_zero, zero_mul], ?_⟩
  rintro α hα ⟨J', h₀, C, hmatch⟩
  let hT := isTree_regularTreeGraph 3; let r := regularTreeRoot 3
  let _ : Fintype (ballFinset hT r 1) := inferInstance
  let J_adj : Matrix (ballFinset hT r 1) (ballFinset hT r 1) ℝ := Matrix.of fun u v ↦
    @ite _ ((regularTreeGraph 3).Adj u.1 v.1) (Classical.propDecidable _) J' 0
  let s_flip : Bool → ballFinset hT r 1 → Bool × Fin 3 := fun b u ↦
    if u.1 = r then (b, 0) else (!b, 0)
  let s_const : Bool → ballFinset hT r 1 → Bool × Fin 3 := fun b _ ↦ (b, 0)
  have hs_flip : ∀ b u, s_flip b u = if u.1 = r then (b, 0) else (!b, 0) := fun _ _ ↦ rfl
  have hs_const : ∀ b u, s_const b u = (b, 0) := fun _ _ ↦ rfl
  have h1 := hmatch (s_flip true); have h2 := hmatch (s_flip false)
  have h3 := hmatch (s_const true); have h4 := hmatch (s_const false)
  change isingExtFieldSubstHamiltonian hT r 2 1 α 1 _ =
    ProbabilityTheory.isingHamiltonian J_adj (fun _ ↦ h₀) _ + C at h1 h2 h3 h4
  have hshell_eq : shellFinset hT r 1 = (ballFinset hT r 1).erase r := by
    ext v; simp only [mem_shellFinset_iff, Finset.mem_erase, mem_ballFinset_iff]
    exact ⟨fun hv ↦ ⟨fun h ↦ by rw [h, SimpleGraph.dist_self] at hv; omega, by omega⟩,
      fun ⟨hne, hv⟩ ↦ le_antisymm hv (hT.connected.pos_dist_of_ne hne.symm)⟩
  have hcard_sh : (shellFinset hT r 1).card = 3 := by
    have hW1 : shellFinset hT r 1 = directSuccessors hT r r := by
      ext y; rw [mem_shellFinset_iff, mem_directSuccessors_iff_dist, SimpleGraph.dist_self,
        zero_add, ← dist_eq_one_iff_adj]; exact and_self_iff.symm
    rw [hW1]; exact card_directSuccessors_regularTreeRoot 2
  have hf_sum : ∀ σ : ballFinset hT r 1 → Bool × Fin 3,
      (∑ u : ballFinset hT r 1,
          (if u.1 ∈ ballFinset hT r 0 then α ^ 2 else α ^ 2 / ((2 : ℝ) + 1)) *
            isingSpin (σ u).1) =
        α ^ 2 * isingSpin (σ ⟨r, root_mem_ballFinset hT r 1⟩).1 +
          (α ^ 2 / 3) * ∑ u ∈ shellFinset hT r 1,
            isingSpin (extendConfig (ballFinset hT r 1) σ u).1 := fun σ ↦ by
    have hcoe : (∑ u : ballFinset hT r 1,
          (if u.1 ∈ ballFinset hT r 0 then α ^ 2 else α ^ 2 / ((2 : ℝ) + 1)) *
            isingSpin (σ u).1) =
        ∑ u ∈ ballFinset hT r 1,
          (if u = r then α ^ 2 else α ^ 2 / 3) *
            isingSpin (extendConfig (ballFinset hT r 1) σ u).1 := by
      rw [← Finset.sum_coe_sort (ballFinset hT r 1)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [ballFinset_zero, Finset.mem_singleton, extendConfig_of_mem _ u.2]
      split_ifs <;> norm_num
    have hrr : (if r = r then α ^ 2 else α ^ 2 / 3) = α ^ 2 := by simp
    rw [hcoe, ← Finset.add_sum_erase _ _ (root_mem_ballFinset hT r 1),
      extendConfig_of_mem _ (root_mem_ballFinset hT r 1), hrr, ← hshell_eq]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hne : u ≠ r := fun e ↦ by rw [e, mem_shellFinset_iff, SimpleGraph.dist_self] at hu; omega
    simp only [hne, ite_false]
  have hsum_v : ∀ σ : ballFinset hT r 1 → Bool × Fin 3,
      (∑ u : ballFinset hT r 1, h₀ * isingSpin (σ u).1) =
        h₀ * (isingSpin (σ ⟨r, root_mem_ballFinset hT r 1⟩).1 +
          ∑ u ∈ shellFinset hT r 1,
            isingSpin (extendConfig (ballFinset hT r 1) σ u).1) := fun σ ↦ by
    have hcoe : (∑ u : ballFinset hT r 1, isingSpin (σ u).1) =
        ∑ u ∈ ballFinset hT r 1, isingSpin (extendConfig (ballFinset hT r 1) σ u).1 := by
      rw [← Finset.sum_coe_sort (ballFinset hT r 1)
        (fun u ↦ isingSpin (extendConfig (ballFinset hT r 1) σ u).1)]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [extendConfig_of_mem _ u.2]
    rw [← Finset.mul_sum, hcoe, ← Finset.add_sum_erase _ _ (root_mem_ballFinset hT r 1),
      extendConfig_of_mem _ (root_mem_ballFinset hT r 1), ← hshell_eq]
  have hj_flip : ∀ (a : Bool) (u v : ballFinset hT r 1), (regularTreeGraph 3).Adj u.1 v.1 →
      isingSpin (s_flip a u).1 * isingSpin (s_flip a v).1 = -1 := fun a u v hadj ↦ by
    have hu1 : u.1 = r ∨ v.1 = r := by
      have hu := (mem_ballFinset_iff hT r).mp u.2
      have hv := (mem_ballFinset_iff hT r).mp v.2
      by_contra hnone; push Not at hnone
      have hdu : (regularTreeGraph 3).dist r u.1 = 1 :=
        le_antisymm hu (hT.connected.pos_dist_of_ne (Ne.symm hnone.1))
      have hdv : (regularTreeGraph 3).dist r v.1 = 1 :=
        le_antisymm hv (hT.connected.pos_dist_of_ne (Ne.symm hnone.2))
      have hpar := (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj
      rcases hpar with hc | hc <;> have hd := hc.vertexLength_eq <;>
        rw [vertexLength_def, vertexLength_def] at hd <;> omega
    rcases hu1 with hr_u | hr_v
    · have hv_ne : v.1 ≠ r := fun hv_eq ↦ hadj.ne (hr_u.trans hv_eq.symm)
      simp only [hs_flip, hr_u, hv_ne, ite_true, ite_false, isingSpin_not]
      cases a <;> norm_num
    · have hu_ne : u.1 ≠ r := fun hu_eq ↦ hadj.ne (hu_eq.trans hr_v.symm)
      simp only [hs_flip, hu_ne, hr_v, ite_true, ite_false, isingSpin_not]
      cases a <;> norm_num
  have hS_pair : (∑ i : ballFinset hT r 1, ∑ j : ballFinset hT r 1,
        J_adj i j * isingSpin (s_flip true i).1 * isingSpin (s_flip true j).1) =
      ∑ i : ballFinset hT r 1, ∑ j : ballFinset hT r 1,
        J_adj i j * isingSpin (s_flip false i).1 * isingSpin (s_flip false j).1 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [J_adj, Matrix.of_apply]; split_ifs with hadj
    · simp_rw [mul_assoc, hj_flip true i j hadj, hj_flip false i j hadj]
    · simp
  have hS_flip : (∑ i : ballFinset hT r 1, ∑ j : ballFinset hT r 1,
        (@ite _ ((regularTreeGraph 3).Adj i.1 j.1) (Classical.propDecidable _) (α * 1) 0) *
          isingSpin (s_flip true i).1 * isingSpin (s_flip true j).1) =
      ∑ i : ballFinset hT r 1, ∑ j : ballFinset hT r 1,
        (@ite _ ((regularTreeGraph 3).Adj i.1 j.1) (Classical.propDecidable _) (α * 1) 0) *
          isingSpin (s_flip false i).1 * isingSpin (s_flip false j).1 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hadj
    · simp_rw [mul_assoc, hj_flip true i j hadj, hj_flip false i j hadj]
    · simp
  have hsh_sum : ∀ (σ : ballFinset hT r 1 → Bool × Fin 3) (c : ℝ),
      (∀ u ∈ shellFinset hT r 1, isingSpin (extendConfig (ballFinset hT r 1) σ u).1 = c) →
      (∑ u ∈ shellFinset hT r 1, isingSpin (extendConfig (ballFinset hT r 1) σ u).1) = 3 * c := by
    intro σ c hc; rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_sh, nsmul_eq_mul]; norm_num
  have hsh_ft : (∑ u ∈ shellFinset hT r 1,
      isingSpin (extendConfig (ballFinset hT r 1) (s_flip true) u).1) = -3 := by
    rw [hsh_sum (s_flip true) (-1) fun u hu ↦ by
      have hne : u ≠ r := fun e ↦ by rw [e, mem_shellFinset_iff, SimpleGraph.dist_self] at hu; omega
      rw [extendConfig_of_mem _ (shellFinset_subset_ballFinset hT r 1 hu), hs_flip]
      simp only [hne, ite_false, isingSpin_not, isingSpin_true]]; norm_num
  have hsh_ff : (∑ u ∈ shellFinset hT r 1,
      isingSpin (extendConfig (ballFinset hT r 1) (s_flip false) u).1) = 3 := by
    rw [hsh_sum (s_flip false) 1 fun u hu ↦ by
      have hne : u ≠ r := fun e ↦ by rw [e, mem_shellFinset_iff, SimpleGraph.dist_self] at hu; omega
      rw [extendConfig_of_mem _ (shellFinset_subset_ballFinset hT r 1 hu), hs_flip]
      simp only [hne, ite_false, isingSpin_not, isingSpin_false]; norm_num]; norm_num
  have hsh_ct : (∑ u ∈ shellFinset hT r 1,
      isingSpin (extendConfig (ballFinset hT r 1) (s_const true) u).1) = 3 := by
    rw [hsh_sum (s_const true) 1 fun u hu ↦ by
      rw [extendConfig_of_mem _ (shellFinset_subset_ballFinset hT r 1 hu)]
      exact isingSpin_true]; norm_num
  have hsh_cf : (∑ u ∈ shellFinset hT r 1,
      isingSpin (extendConfig (ballFinset hT r 1) (s_const false) u).1) = -3 := by
    rw [hsh_sum (s_const false) (-1) fun u hu ↦ by
      rw [extendConfig_of_mem _ (shellFinset_subset_ballFinset hT r 1 hu)]
      exact isingSpin_false]; norm_num
  have hs_flip_r : ∀ (b : Bool) (hr : regularTreeRoot 3 ∈ ballFinset hT r 1),
      (s_flip b ⟨regularTreeRoot 3, hr⟩).1 = b := fun b _ ↦ by
    dsimp only [s_flip, r]; simp only [ite_true]
  rw [isingExtFieldSubstHamiltonian_eq_isingHamiltonian 2 1 α le_rfl,
    ProbabilityTheory.isingHamiltonian_def, ProbabilityTheory.isingHamiltonian_def] at h1 h2 h3 h4
  dsimp only [Nat.cast_ofNat] at h1 h2 h3 h4
  simp only [Nat.sub_self, Matrix.of_apply] at h1 h2 h3 h4
  dsimp only [hT, r] at hf_sum hsum_v hsh_ft hsh_ff hsh_ct hsh_cf hS_pair hS_flip hs_flip_r
  rw [hf_sum, hsh_ft, hsum_v, hsh_ft] at h1
  erw [hS_pair, hS_flip] at h1
  rw [hf_sum, hsh_ff, hsum_v, hsh_ff] at h2
  rw [hf_sum, hsh_ct, hsum_v, hsh_ct] at h3
  rw [hf_sum, hsh_cf, hsum_v, hsh_cf] at h4
  simp only [hs_flip_r, hs_const, isingSpin_true, isingSpin_false] at h1 h2 h3 h4
  have hC : h₀ = 0 := by linarith [h1, h2]
  have hS_const : (∑ i : ballFinset hT r 1, ∑ j : ballFinset hT r 1,
        J_adj i j * (1 : ℝ) * 1) =
      ∑ i : ballFinset hT r 1, ∑ j : ballFinset hT r 1, J_adj i j * (-1) * (-1) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hS_c0 : (∑ i : ballFinset hT r 1, ∑ j : ballFinset hT r 1,
        (@ite _ ((regularTreeGraph 3).Adj i.1 j.1) (Classical.propDecidable _) (α * 1) 0) *
          (1 : ℝ) * 1) =
      ∑ i : ballFinset hT r 1, ∑ j : ballFinset hT r 1,
        (@ite _ ((regularTreeGraph 3).Adj i.1 j.1) (Classical.propDecidable _) (α * 1) 0) *
          (-1) * (-1) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  dsimp only [hT, r] at hS_const hS_c0
  rw [hC, zero_mul, sub_zero] at h3 h4
  erw [hS_const, hS_c0] at h3
  exact hα (sq_eq_zero_iff.mp (by linarith [h3, h4]))

/-- Literal printed substitution of Remark `comp1` item (3): uses $\delta_{1,\sigma(x)}$ on the
Ising spin `σ` (comparing `(σ x).1` against `+1`) inside the Potts coupling. -/
@[expose] noncomputable def pottsExtFieldPrintedSubst {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) {q : ℕ} [NeZero q] (k : ℕ) (J_P₀ α : ℝ)
    (n : ℕ) (σ : ballFinset hG x₀ n → Bool × Fin q) : ℝ :=
  -(1 - α) * ∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦
      (J_P₀ + α / ((k : ℝ) + 1) *
        ((if (extendConfig _ σ x).1 = true then (1 : ℝ) else 0) +
          (if (extendConfig _ σ y).1 = true then (1 : ℝ) else 0))) *
        (if (extendConfig _ σ x).2 = (extendConfig _ σ y).2 then 1 else 0),
    fun x y ↦ by simp only [add_comm, eq_comm]⟩ e

/-- Spin-corrected substitution of Remark `comp1` item (3), replacing $\sigma$ with the Potts
spin $s$ at a distinguished state `s₀ : Fin q`. -/
@[expose] noncomputable def pottsExtFieldCorrectedSubst {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) {q : ℕ} [NeZero q] (k : ℕ) (J_P₀ α : ℝ)
    (s₀ : Fin q) (n : ℕ) (σ : ballFinset hG x₀ n → Bool × Fin q) : ℝ :=
  -(1 - α) * ∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦
      (J_P₀ + α / ((k : ℝ) + 1) *
        ((if (extendConfig _ σ x).2 = s₀ then (1 : ℝ) else 0) +
          (if (extendConfig _ σ y).2 = s₀ then (1 : ℝ) else 0))) *
        (if (extendConfig _ σ x).2 = (extendConfig _ σ y).2 then 1 else 0),
    fun x y ↦ by simp only [add_comm, eq_comm]⟩ e

/-- Genuine $q$-state Potts Hamiltonian on $V_n$ with coupling `J_P'` and external single-site
field `h₀` favoring Potts state `s₀ : Fin q`. -/
@[expose] noncomputable def pottsHamiltonianWithField {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) {q : ℕ} [NeZero q] (J_P' h₀ : ℝ)
    (s₀ : Fin q) (n : ℕ) (σ : ballFinset hG x₀ n → Bool × Fin q) : ℝ :=
  -J_P' * ∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦
      if (extendConfig _ σ x).2 = (extendConfig _ σ y).2 then (1 : ℝ) else 0,
    fun x y ↦ by simp only [eq_comm]⟩ e -
    h₀ * ∑ u : ballFinset hG x₀ n, if (σ u).2 = s₀ then (1 : ℝ) else 0

/-- At $\alpha = 0$, the perturbation in Remark `comp1` item (3) vanishes identically, leaving
only the zero-field Potts Hamiltonian. -/
theorem pottsExtFieldPrintedSubst_alpha_zero {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) {q : ℕ} [NeZero q] (k : ℕ) (J_P₀ : ℝ)
    (n : ℕ) (σ : ballFinset hG x₀ n → Bool × Fin q) :
    pottsExtFieldPrintedSubst hG x₀ k J_P₀ 0 n σ =
      isingPottsHamiltonian hG x₀ (fun _ _ ↦ 0) (fun _ _ ↦ J_P₀)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 0 n σ := by
  rw [pottsExtFieldPrintedSubst, isingPottsHamiltonian_alpha_zero]
  simp only [sub_zero, zero_div, zero_mul, add_zero, neg_one_mul]

/-- Exact expansion of `pottsExtFieldCorrectedSubst`: multiplying $(\delta_{s(x), s_0} +
\delta_{s(y), s_0})$ by $\delta_{s(x), s(y)}$ yields the two-body pair-indicator term
$2\,\delta_{s(x), s_0}\delta_{s(y), s_0}$, rather than a single-site external field. -/
theorem pottsExtFieldCorrectedSubst_eq_pair {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) {q : ℕ} [NeZero q] (k : ℕ) (J_P₀ α : ℝ)
    (s₀ : Fin q) (n : ℕ) (σ : ballFinset hG x₀ n → Bool × Fin q) :
    pottsExtFieldCorrectedSubst hG x₀ k J_P₀ α s₀ n σ =
      -(1 - α) * J_P₀ * ∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦
          if (extendConfig _ σ x).2 = (extendConfig _ σ y).2 then (1 : ℝ) else 0,
        fun x y ↦ by simp only [eq_comm]⟩ e -
        (2 * α * (1 - α) / ((k : ℝ) + 1)) *
          ∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦
            if (extendConfig _ σ x).2 = s₀ ∧ (extendConfig _ σ y).2 = s₀ then (1 : ℝ) else 0,
          fun x y ↦ by simp only [and_comm]⟩ e := by
  rw [pottsExtFieldCorrectedSubst]
  have hs : ∀ x y : V,
      (J_P₀ + α / ((k : ℝ) + 1) *
        ((if (extendConfig (ballFinset hG x₀ n) σ x).2 = s₀ then (1 : ℝ) else 0) +
          (if (extendConfig (ballFinset hG x₀ n) σ y).2 = s₀ then (1 : ℝ) else 0))) *
        (if (extendConfig (ballFinset hG x₀ n) σ x).2 =
          (extendConfig (ballFinset hG x₀ n) σ y).2 then 1 else 0) =
      J_P₀ * (if (extendConfig (ballFinset hG x₀ n) σ x).2 =
          (extendConfig (ballFinset hG x₀ n) σ y).2 then 1 else 0) +
        (2 * α / ((k : ℝ) + 1)) *
          (if (extendConfig (ballFinset hG x₀ n) σ x).2 = s₀ ∧
            (extendConfig (ballFinset hG x₀ n) σ y).2 = s₀ then 1 else 0) := fun x y ↦ by
    set a := (extendConfig (ballFinset hG x₀ n) σ x).2
    set b := (extendConfig (ballFinset hG x₀ n) σ y).2
    by_cases hxy : a = b
    · rw [hxy]; by_cases hb : b = s₀
      · simp [hb]; ring
      · simp [hb]
    · have hand : ¬(a = s₀ ∧ b = s₀) := fun h ↦ hxy (h.1.trans h.2.symm)
      simp only [hxy, hand, ite_false, mul_zero, add_zero]
  have hsum_eq : (∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦ (J_P₀ + α / ((k : ℝ) + 1) *
          ((if (extendConfig _ σ x).2 = s₀ then (1 : ℝ) else 0) +
            (if (extendConfig _ σ y).2 = s₀ then (1 : ℝ) else 0))) *
          (if (extendConfig _ σ x).2 = (extendConfig _ σ y).2 then 1 else 0),
        fun x y ↦ by simp only [add_comm, eq_comm]⟩ e) =
      J_P₀ * (∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦
          if (extendConfig _ σ x).2 = (extendConfig _ σ y).2 then (1 : ℝ) else 0,
        fun x y ↦ by simp only [eq_comm]⟩ e) +
        (2 * α / ((k : ℝ) + 1)) * (∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦
          if (extendConfig _ σ x).2 = s₀ ∧ (extendConfig _ σ y).2 = s₀ then (1 : ℝ) else 0,
        fun x y ↦ by simp only [and_comm]⟩ e) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by
      induction e using Sym2.ind with | _ x y => simp only [Sym2.lift_mk]; exact hs x y
  rw [hsum_eq]; ring

/-- Counterexample for Remark `comp1` item (3) on `regularTreeGraph 3` ($k = 2, q = 3, n = 1,
\alpha = 1/2, J_{P,0} = 1$):
1. The literal formula `pottsExtFieldPrintedSubst` depends strictly on the Ising spin `σ` (taking
   distinct values on two configurations with identical Potts spins `s`).
2. Even after replacing `σ` by the Potts spin `s` (`pottsExtFieldCorrectedSubst`), no choice of
   coupling `J'`, single-site field `h₀`, and additive constant `C` makes it agree with
   `pottsHamiltonianWithField` across all configurations on $V_1$. -/
theorem counterexample_comp1_potts_extField :
    (∃ σ₁ σ₂ : ballFinset (isTree_regularTreeGraph 3) (regularTreeRoot 3) 1 → Bool × Fin 3,
      (∀ u, (σ₁ u).2 = (σ₂ u).2) ∧
      pottsExtFieldPrintedSubst (isTree_regularTreeGraph 3) (regularTreeRoot 3)
        2 1 (1 / 2) 1 σ₁ ≠
      pottsExtFieldPrintedSubst (isTree_regularTreeGraph 3) (regularTreeRoot 3)
        2 1 (1 / 2) 1 σ₂) ∧
    (¬ ∃ J' h₀ C : ℝ, ∀ (s₀ : Fin 3)
        (σ : ballFinset (isTree_regularTreeGraph 3) (regularTreeRoot 3) 1 → Bool × Fin 3),
      pottsExtFieldCorrectedSubst (isTree_regularTreeGraph 3) (regularTreeRoot 3)
        2 1 (1 / 2) s₀ 1 σ =
      pottsHamiltonianWithField (isTree_regularTreeGraph 3) (regularTreeRoot 3)
        J' h₀ s₀ 1 σ + C) := by
  classical
  let hT := isTree_regularTreeGraph 3; let r := regularTreeRoot 3
  let _ : Fintype (ballFinset hT r 1) := inferInstance
  have hr_mem : r ∈ ballFinset hT r 1 := root_mem_ballFinset hT r 1
  have hedge : edgeFinsetInBall hT r 1 =
      (directSuccessors hT r r).image fun y ↦ s(r, y) := by
    ext e; induction e using Sym2.ind with | _ u v =>
    rw [mk_mem_edgeFinsetInBall_iff, Finset.mem_image]
    simp only [mem_ballFinset_iff, mem_directSuccessors_iff_dist, SimpleGraph.dist_self,
      zero_add, Sym2.eq_iff]
    refine ⟨fun ⟨hu, hv, hadj⟩ ↦ ?_, ?_⟩
    · rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hc | hc
      · have hd := (hT.isChild_iff_adj_and_dist_eq.mp hc).2
        have hur : r = u := hT.connected.dist_eq_zero_iff.mp (by omega)
        subst u; rw [SimpleGraph.dist_self, zero_add] at hd
        exact ⟨v, ⟨hadj, hd⟩, Or.inl ⟨rfl, rfl⟩⟩
      · have hd := (hT.isChild_iff_adj_and_dist_eq.mp hc).2
        have hvr : r = v := hT.connected.dist_eq_zero_iff.mp (by omega)
        subst v; rw [SimpleGraph.dist_self, zero_add] at hd
        exact ⟨u, ⟨hadj.symm, hd⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨y, ⟨hadj, hdy⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨by rw [SimpleGraph.dist_self]; omega, by omega, hadj⟩
      · exact ⟨by omega, by rw [SimpleGraph.dist_self]; omega, hadj.symm⟩
  have hinj : Function.Injective (fun y : RegularTreeVertex 3 ↦ s(r, y)) := fun y₁ y₂ h ↦
    (Sym2.eq_iff.mp h).elim (fun h' ↦ h'.2) (fun h' ↦ h'.2.trans h'.1)
  have hsum_edge : ∀ g : RegularTreeVertex 3 → RegularTreeVertex 3 → ℝ,
      (hg : ∀ x y, g x y = g y x) →
      (∑ e ∈ edgeFinsetInBall hT r 1, Sym2.lift ⟨g, hg⟩ e) =
        ∑ y ∈ directSuccessors hT r r, g r y := fun g hg ↦ by
    rw [hedge, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hsucc_ball : ∀ y ∈ directSuccessors hT r r, y ∈ ballFinset hT r 1 := fun y hy ↦
    shellFinset_subset_ballFinset hT r 1 ((mem_directSuccessors_of_mem_shellFinset hT r
      (by rw [shellFinset_zero]; exact Finset.mem_singleton_self r)).mp hy).1
  refine ⟨⟨(fun _ ↦ (true, (0 : Fin 3))), (fun _ ↦ (false, (0 : Fin 3))), fun _ ↦ rfl, ?_⟩, ?_⟩
  · rw [pottsExtFieldPrintedSubst, pottsExtFieldPrintedSubst, hsum_edge, hsum_edge]
    have ht : ∀ y ∈ directSuccessors hT r r,
        (1 + (1 / 2 : ℝ) / ((2 : ℕ) + 1) *
          ((if (extendConfig (ballFinset hT r 1) (fun _ ↦ (true, (0 : Fin 3))) r).1 = true
              then (1 : ℝ) else 0) +
            if (extendConfig (ballFinset hT r 1) (fun _ ↦ (true, (0 : Fin 3))) y).1 = true
              then (1 : ℝ) else 0)) *
          (if (extendConfig (ballFinset hT r 1) (fun _ ↦ (true, (0 : Fin 3))) r).2 =
            (extendConfig (ballFinset hT r 1) (fun _ ↦ (true, (0 : Fin 3))) y).2
            then (1 : ℝ) else 0) = 4 / 3 := fun y hy ↦ by
      rw [extendConfig_of_mem _ hr_mem, extendConfig_of_mem _ (hsucc_ball y hy)]; norm_num
    have hf : ∀ y ∈ directSuccessors hT r r,
        (1 + (1 / 2 : ℝ) / ((2 : ℕ) + 1) *
          ((if (extendConfig (ballFinset hT r 1) (fun _ ↦ (false, (0 : Fin 3))) r).1 = true
              then (1 : ℝ) else 0) +
            if (extendConfig (ballFinset hT r 1) (fun _ ↦ (false, (0 : Fin 3))) y).1 = true
              then (1 : ℝ) else 0)) *
          (if (extendConfig (ballFinset hT r 1) (fun _ ↦ (false, (0 : Fin 3))) r).2 =
            (extendConfig (ballFinset hT r 1) (fun _ ↦ (false, (0 : Fin 3))) y).2
            then (1 : ℝ) else 0) = 1 := fun y hy ↦ by
      rw [extendConfig_of_mem _ hr_mem, extendConfig_of_mem _ (hsucc_ball y hy)]; norm_num
    rw [Finset.sum_congr rfl ht, Finset.sum_congr rfl hf, Finset.sum_const, Finset.sum_const,
      card_directSuccessors_regularTreeRoot 2, nsmul_eq_mul, nsmul_eq_mul]
    norm_num
  · rintro ⟨J', h₀, C, hmatch⟩
    let y₀ : RegularTreeVertex 3 := RegularTreeBranch.branch ⟨0, by decide⟩ []
    have hy₀_succ : y₀ ∈ directSuccessors hT r r := by
      rw [directSuccessors_regularTreeRoot]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have hy₀_ne : y₀ ≠ r := by
      change (RegularTreeBranch.branch ⟨0, by decide⟩ [] : RegularTreeBranch 2) ≠ .base; simp
    have hball_eq : ballFinset hT r 1 = insert r (directSuccessors hT r r) := by
      ext v; simp only [Finset.mem_insert, mem_ballFinset_iff, mem_directSuccessors_iff_dist,
        SimpleGraph.dist_self, zero_add]
      refine ⟨fun hv ↦ ?_, ?_⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with hv0 | hv1
        · exact Or.inl (hT.connected.dist_eq_zero_iff.mp hv0).symm
        · exact Or.inr ⟨dist_eq_one_iff_adj.mp hv1, hv1⟩
      · rintro (rfl | ⟨_, hdv⟩) <;> [rw [SimpleGraph.dist_self]; skip] <;> omega
    have hr_not_succ : r ∉ directSuccessors hT r r := fun hmem ↦ by
      rw [mem_directSuccessors_iff_dist, SimpleGraph.dist_self] at hmem; omega
    let σA : ballFinset hT r 1 → Bool × Fin 3 := fun _ ↦ (true, 1)
    let σD : ballFinset hT r 1 → Bool × Fin 3 := fun u ↦ (true, if u.1 = y₀ then 2 else 1)
    let σB : ballFinset hT r 1 → Bool × Fin 3 := fun u ↦ (true, if u.1 = r then 0 else 1)
    let σC : ballFinset hT r 1 → Bool × Fin 3 := fun _ ↦ (true, 0)
    have hsum_v : ∀ (σ : ballFinset hT r 1 → Bool × Fin 3) (s₀ : Fin 3),
        (∑ u : ballFinset hT r 1, if (σ u).2 = s₀ then (1 : ℝ) else 0) =
          (if (extendConfig (ballFinset hT r 1) σ r).2 = s₀ then (1 : ℝ) else 0) +
            ∑ y ∈ directSuccessors hT r r,
              if (extendConfig (ballFinset hT r 1) σ y).2 = s₀ then (1 : ℝ) else 0 := fun σ s₀ ↦ by
      let f₀ : RegularTreeVertex 3 → ℝ :=
        fun u ↦ if (extendConfig (ballFinset hT r 1) σ u).2 = s₀ then 1 else 0
      have h1 : (∑ u : ballFinset hT r 1, if (σ u).2 = s₀ then (1 : ℝ) else 0) =
          ∑ u ∈ ballFinset hT r 1, f₀ u := by
        rw [← Finset.sum_coe_sort (ballFinset hT r 1) f₀]
        exact Finset.sum_congr rfl fun u _ ↦ by dsimp only [f₀]; rw [extendConfig_of_mem _ u.2]
      rw [h1]
      conv_lhs => rw [hball_eq, Finset.sum_insert hr_not_succ]
    have hA := hmatch 0 σA; have hD := hmatch 0 σD; have hB := hmatch 0 σB; have hC := hmatch 0 σC
    change pottsExtFieldCorrectedSubst hT r 2 1 (1 / 2) 0 1 σA =
      pottsHamiltonianWithField hT r J' h₀ 0 1 σA + C at hA
    change pottsExtFieldCorrectedSubst hT r 2 1 (1 / 2) 0 1 σD =
      pottsHamiltonianWithField hT r J' h₀ 0 1 σD + C at hD
    change pottsExtFieldCorrectedSubst hT r 2 1 (1 / 2) 0 1 σB =
      pottsHamiltonianWithField hT r J' h₀ 0 1 σB + C at hB
    change pottsExtFieldCorrectedSubst hT r 2 1 (1 / 2) 0 1 σC =
      pottsHamiltonianWithField hT r J' h₀ 0 1 σC + C at hC
    simp only [pottsExtFieldCorrectedSubst_eq_pair, pottsHamiltonianWithField, hsum_edge, hsum_v]
      at hA hD hB hC
    have hcard3 : ((directSuccessors hT r r).card : ℝ) = 3 := by
      rw [card_directSuccessors_regularTreeRoot 2]; norm_num
    have hσA_e : (∑ y ∈ directSuccessors hT r r,
        if (extendConfig (ballFinset hT r 1) σA r).2 =
          (extendConfig (ballFinset hT r 1) σA y).2 then (1 : ℝ) else 0) = 3 := by
      have ht : ∀ y ∈ directSuccessors hT r r,
          (if (extendConfig (ballFinset hT r 1) σA r).2 =
            (extendConfig (ballFinset hT r 1) σA y).2 then (1 : ℝ) else 0) = 1 := fun y hy ↦ by
        rw [extendConfig_of_mem _ hr_mem, extendConfig_of_mem _ (hsucc_ball y hy)]; simp [σA]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, hcard3]; ring
    have hσA_p : (∑ y ∈ directSuccessors hT r r,
        if (extendConfig (ballFinset hT r 1) σA r).2 = 0 ∧
          (extendConfig (ballFinset hT r 1) σA y).2 = 0 then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [extendConfig_of_mem _ hr_mem, extendConfig_of_mem _ (hsucc_ball y hy)]; simp [σA]
    have hσA_v : (if (extendConfig (ballFinset hT r 1) σA r).2 = (0 : Fin 3) then (1 : ℝ) else 0) +
        ∑ y ∈ directSuccessors hT r r,
          (if (extendConfig (ballFinset hT r 1) σA y).2 = 0 then (1 : ℝ) else 0) = 0 := by
      rw [extendConfig_of_mem _ hr_mem, Finset.sum_eq_zero fun y hy ↦ by
        rw [extendConfig_of_mem _ (hsucc_ball y hy)]; simp [σA]]
      simp [σA]
    have hσD_e : (∑ y ∈ directSuccessors hT r r,
        if (extendConfig (ballFinset hT r 1) σD r).2 =
          (extendConfig (ballFinset hT r 1) σD y).2 then (1 : ℝ) else 0) = 2 := by
      rw [← Finset.add_sum_erase _ _ hy₀_succ]
      have h0 : (if (extendConfig (ballFinset hT r 1) σD r).2 =
          (extendConfig (ballFinset hT r 1) σD y₀).2 then (1 : ℝ) else 0) = 0 := by
        rw [extendConfig_of_mem _ hr_mem, extendConfig_of_mem _ (hsucc_ball y₀ hy₀_succ)]
        simp [σD, hy₀_ne.symm]
      have hrest : (∑ y ∈ (directSuccessors hT r r).erase y₀,
          if (extendConfig (ballFinset hT r 1) σD r).2 =
            (extendConfig (ballFinset hT r 1) σD y).2 then (1 : ℝ) else 0) = 2 := by
        have ht : ∀ y ∈ (directSuccessors hT r r).erase y₀,
            (if (extendConfig (ballFinset hT r 1) σD r).2 =
              (extendConfig (ballFinset hT r 1) σD y).2 then (1 : ℝ) else 0) = 1 := fun y hy ↦ by
          have hy_b := hsucc_ball y (Finset.mem_of_mem_erase hy)
          rw [extendConfig_of_mem _ hr_mem, extendConfig_of_mem _ hy_b]
          simp [σD, hy₀_ne.symm, Finset.ne_of_mem_erase hy]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_erase_of_mem hy₀_succ,
          card_directSuccessors_regularTreeRoot 2]; norm_num
      rw [h0, zero_add, hrest]
    have hσD_p : (∑ y ∈ directSuccessors hT r r,
        if (extendConfig (ballFinset hT r 1) σD r).2 = 0 ∧
          (extendConfig (ballFinset hT r 1) σD y).2 = 0 then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [extendConfig_of_mem _ hr_mem, extendConfig_of_mem _ (hsucc_ball y hy)]
      simp [σD, hy₀_ne.symm]
    have hσD_v : (if (extendConfig (ballFinset hT r 1) σD r).2 = (0 : Fin 3) then (1 : ℝ) else 0) +
        ∑ y ∈ directSuccessors hT r r,
          (if (extendConfig (ballFinset hT r 1) σD y).2 = 0 then (1 : ℝ) else 0) = 0 := by
      rw [extendConfig_of_mem _ hr_mem, Finset.sum_eq_zero fun y hy ↦ by
        rw [extendConfig_of_mem _ (hsucc_ball y hy)]
        by_cases hy0 : y = y₀ <;> simp [σD, hy0]]
      simp [σD, hy₀_ne.symm]
    have hσB_e : (∑ y ∈ directSuccessors hT r r,
        if (extendConfig (ballFinset hT r 1) σB r).2 =
          (extendConfig (ballFinset hT r 1) σB y).2 then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hne : y ≠ r := fun e ↦ hr_not_succ (e ▸ hy)
      rw [extendConfig_of_mem _ hr_mem, extendConfig_of_mem _ (hsucc_ball y hy)]
      simp [σB, hne]
    have hσB_p : (∑ y ∈ directSuccessors hT r r,
        if (extendConfig (ballFinset hT r 1) σB r).2 = 0 ∧
          (extendConfig (ballFinset hT r 1) σB y).2 = 0 then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hne : y ≠ r := fun e ↦ hr_not_succ (e ▸ hy)
      rw [extendConfig_of_mem _ hr_mem, extendConfig_of_mem _ (hsucc_ball y hy)]
      simp [σB, hne]
    have hσB_v : (if (extendConfig (ballFinset hT r 1) σB r).2 = (0 : Fin 3) then (1 : ℝ) else 0) +
        ∑ y ∈ directSuccessors hT r r,
          (if (extendConfig (ballFinset hT r 1) σB y).2 = 0 then (1 : ℝ) else 0) = 1 := by
      rw [extendConfig_of_mem _ hr_mem, Finset.sum_eq_zero fun y hy ↦ by
        have hne : y ≠ r := fun e ↦ hr_not_succ (e ▸ hy)
        rw [extendConfig_of_mem _ (hsucc_ball y hy)]; simp [σB, hne]]
      simp [σB]
    have hσC_e : (∑ y ∈ directSuccessors hT r r,
        if (extendConfig (ballFinset hT r 1) σC r).2 =
          (extendConfig (ballFinset hT r 1) σC y).2 then (1 : ℝ) else 0) = 3 := by
      have ht : ∀ y ∈ directSuccessors hT r r,
          (if (extendConfig (ballFinset hT r 1) σC r).2 =
            (extendConfig (ballFinset hT r 1) σC y).2 then (1 : ℝ) else 0) = 1 := fun y hy ↦ by
        rw [extendConfig_of_mem _ hr_mem, extendConfig_of_mem _ (hsucc_ball y hy)]; simp [σC]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, hcard3]; ring
    have hσC_p : (∑ y ∈ directSuccessors hT r r,
        if (extendConfig (ballFinset hT r 1) σC r).2 = 0 ∧
          (extendConfig (ballFinset hT r 1) σC y).2 = 0 then (1 : ℝ) else 0) = 3 := by
      have ht : ∀ y ∈ directSuccessors hT r r,
          (if (extendConfig (ballFinset hT r 1) σC r).2 = 0 ∧
            (extendConfig (ballFinset hT r 1) σC y).2 = 0 then (1 : ℝ) else 0) = 1 :=
        fun y hy ↦ by
          rw [extendConfig_of_mem _ hr_mem, extendConfig_of_mem _ (hsucc_ball y hy)]; simp [σC]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, hcard3]; ring
    have hσC_v : (if (extendConfig (ballFinset hT r 1) σC r).2 = (0 : Fin 3) then (1 : ℝ) else 0) +
        ∑ y ∈ directSuccessors hT r r,
          (if (extendConfig (ballFinset hT r 1) σC y).2 = 0 then (1 : ℝ) else 0) = 4 := by
      have ht : ∀ y ∈ directSuccessors hT r r,
          (if (extendConfig (ballFinset hT r 1) σC y).2 = (0 : Fin 3) then (1 : ℝ) else 0) = 1 :=
        fun y hy ↦ by rw [extendConfig_of_mem _ (hsucc_ball y hy)]; simp [σC]
      rw [extendConfig_of_mem _ hr_mem, Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul,
        hcard3]; simp [σC]; norm_num
    rw [hσA_e, hσA_p, hσA_v] at hA
    rw [hσD_e, hσD_p, hσD_v] at hD
    rw [hσB_e, hσB_p, hσB_v] at hB
    rw [hσC_e, hσC_p, hσC_v] at hC
    linarith

end ExternalFieldRemarks

end Papers.arxiv_2511_01507
