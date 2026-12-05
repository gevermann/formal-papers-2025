module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana Silva Canella, Norai Romeu Rocco,
   "The Non-Abelian Tensor Square of Finite Metacyclic Groups", arXiv:2510.16178,
   https://arxiv.org/abs/2510.16178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Presentation.PowerConjugate.Basic
public import Papers.arxiv_2510_16178.Metacyclic
public import Papers.arxiv_2510_16178.NuGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Commutativity of $G \otimes G$, Polycyclic Presentation of $\nu(H)$, and Diagonal Generators

This module formalizes the structural results of Section 3 of Canella and Rocco
(`arXiv:2510.16178`) in Lean with standard axioms:

- Abelianness of the non-abelian tensor square $G \otimes G$ for finite metacyclic groups
  $G = g(a, b; m, n, r, s)$ (`cor:g'cyclic`);
- A metacyclic counterexample $g(a, b; 3, 2, 2, 0) \cong S_3$ to the printed commutator identity
  in Lemma 3.2(ii);
- Rocco's polycyclic presentation of $\nu(H)$ and generator characterization of $\Upsilon(H)$
  for finite solvable groups with a power-conjugate generating sequence (`Rocco.nu`), specialized
  to the 4-generator presentation $\nu(G) = \langle a, b, a^\varphi, b^\varphi \mid \mathcal{R},
  \mathcal{R}^\varphi, \mathcal{W} \rangle$ (`cor:poly:nu`);
- Explicit generation of $\Delta(G)$ by $[a, a^\varphi]$, $[b, b^\varphi]$, and
  $[a, b^\varphi][b, a^\varphi]$, yielding $\Upsilon(G) = \Delta(G) \langle [a, b^\varphi] \rangle$
  (`rem:delta`).

## Main declarations

- `Papers.arxiv_2510_16178.MetacyclicGroup.isCyclic_commutator`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.isMulCommutative_nonabelianTensorSquare`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.isMulCommutative_upsilonSubgroup`.
- `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_rcomm_right_printed_ne_metacyclic3220`.
- `Papers.arxiv_2510_16178.pcNuRelSet`, `Papers.arxiv_2510_16178.PCNuGroup`,
  `Papers.arxiv_2510_16178.pcNuToNu`, `Papers.arxiv_2510_16178.pcNuToNu_of_inl`,
  `Papers.arxiv_2510_16178.pcNuToNu_of_inr`, `Papers.arxiv_2510_16178.pcNuToNu_surjective`,
  `Papers.arxiv_2510_16178.upsilonSubgroup_eq_closure_of_powerConjugate`.
- `Papers.arxiv_2510_16178.metacyclicNuRelSet`,
  `Papers.arxiv_2510_16178.MetacyclicNuGroup`,
  `Papers.arxiv_2510_16178.metacyclicNuToNu`,
  `Papers.arxiv_2510_16178.metacyclicNuToNu_of_zero`,
  `Papers.arxiv_2510_16178.metacyclicNuToNu_of_one`,
  `Papers.arxiv_2510_16178.metacyclicNuToNu_of_two`,
  `Papers.arxiv_2510_16178.metacyclicNuToNu_of_three`,
  `Papers.arxiv_2510_16178.metacyclicNuToNu_surjective`,
  `Papers.arxiv_2510_16178.upsilonSubgroup_metacyclic_eq_closure`.
- `Papers.arxiv_2510_16178.deltaSubgroup_metacyclic_eq_closure`,
  `Papers.arxiv_2510_16178.upsilonSubgroup_metacyclic_eq_delta_sup_zpowers`.

## Source correspondence

- Corollary 3.1 (, 275–278): `MetacyclicGroup.isCyclic_commutator`,
  `MetacyclicGroup.isMulCommutative_nonabelianTensorSquare`,
  `MetacyclicGroup.isMulCommutative_upsilonSubgroup`.
- Lemma 3.2(ii) (, 285):
  `MetacyclicGroup.nuComm_rcomm_right_printed_ne_metacyclic3220`.
- Theorem 3.4 (, 306–310, quotient map and part `(ii)`; isomorphism part `(i)` in
  `Papers.arxiv_2510_16178.PolycyclicNuIso`): `pcNuRelSet`, `PCNuGroup`, `pcNuToNu`,
  `pcNuToNu_surjective`, `upsilonSubgroup_eq_closure_of_powerConjugate`.
- Corollary 3.5 (, 313–333, quotient map; isomorphism in
  `Papers.arxiv_2510_16178.PolycyclicNuIso`): `metacyclicNuRelSet`, `MetacyclicNuGroup`,
  `metacyclicNuToNu`, `metacyclicNuToNu_surjective`, `upsilonSubgroup_metacyclic_eq_closure`.
- Remark 3.6 (, 335–337): `deltaSubgroup_metacyclic_eq_closure`,
  `upsilonSubgroup_metacyclic_eq_delta_sup_zpowers`.

## Formalization Notes

- Lemma 3.2(ii) (, line 285) prints `[g₁, [g₂, g₃]^φ] = [g₁, g₂, g₃^φ]⁻¹`,
  disproved on `MetacyclicGroup 3 2 2 0` in `nuComm_rcomm_right_printed_ne_metacyclic3220`.

-/

public section

namespace Papers.arxiv_2510_16178

/-! ### 1. Abelianness of $G \otimes G$ for Metacyclic Groups and Erratum Witness -/

namespace MetacyclicGroup

/-- For any positive $n$, the derived subgroup $G'$ of $G = g(a, b; m, n, r, s)$ is cyclic. -/
instance instIsCyclicCommutator (m n r s : ℕ) [NeZero n] :
    IsCyclic (_root_.commutator (MetacyclicGroup m n r s)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [commutator_eq_zpowers hn]
  infer_instance

/-- For $n > 0$, the derived subgroup $G'$ of $G = g(a, b; m, n, r, s)$ is cyclic. -/
theorem isCyclic_commutator {m n r s : ℕ} (hn : 0 < n) :
    IsCyclic (_root_.commutator (MetacyclicGroup m n r s)) := by
  have : NeZero n := ⟨hn.ne'⟩
  infer_instance

/-- Whenever $n > 0$, the subgroup $\Upsilon(G) \le \nu(G)$ for $G = g(a, b; m, n, r, s)$ is
commutative. -/
theorem isMulCommutative_upsilonSubgroup {m n r s : ℕ} (hn : 0 < n) :
    IsMulCommutative (upsilonSubgroup (MetacyclicGroup m n r s)) := by
  have : IsCyclic (_root_.commutator (MetacyclicGroup m n r s)) := isCyclic_commutator hn
  exact isMulCommutative_upsilonSubgroup_of_isCyclic_commutator

/-- Whenever $n > 0$, the non-abelian tensor square $G \otimes G$ of $G = g(a, b; m, n, r, s)$ is
commutative. -/
theorem isMulCommutative_nonabelianTensorSquare {m n r s : ℕ} (hn : 0 < n) :
    IsMulCommutative (NonabelianTensorSquare (MetacyclicGroup m n r s)) := by
  have : IsCyclic (_root_.commutator (MetacyclicGroup m n r s)) := isCyclic_commutator hn
  exact isMulCommutative_nonabelianTensorSquare_of_isCyclic_commutator

/-- Counterexample on $G = g(a, b; 3, 2, 2, 0) \cong S_3$ showing that the formula
$[g_1, [g_2, g_3]^\varphi] = [g_1, g_2, g_3^\varphi]^{-1}$ fails at $(b, a, b)$. -/
theorem nuComm_rcomm_right_printed_ne_metacyclic3220 :
    ∃ g₁ g₂ g₃ : MetacyclicGroup 3 2 2 0,
      nuComm g₁ (rcomm g₂ g₃) ≠ (rcomm (rcomm (NuGroup.inlHom g₁) (NuGroup.inlHom g₂))
        (NuGroup.inrHom g₃))⁻¹ := by
  refine ⟨genB, genA, genB, fun h ↦ ?_⟩
  have hrho := congrArg rhoHom h
  simp only [rhoHom_nuComm, map_inv, map_rcomm, rhoHom_inlHom, rhoHom_inrHom] at hrho
  have ha3 : (genA : MetacyclicGroup 3 2 2 0) ^ 3 = 1 := genA_pow_m
  have hab : rcomm (genA : MetacyclicGroup 3 2 2 0) genB = genA := by
    rw [rcomm_def, rcomm_genA_genB]
    norm_num
  have hconj_inv : (genB : MetacyclicGroup 3 2 2 0)⁻¹ * genA⁻¹ * genB = genA := by
    have hc : (genB : MetacyclicGroup 3 2 2 0)⁻¹ * genA * genB = genA ^ 2 := conj_genA_genB
    calc (genB : MetacyclicGroup 3 2 2 0)⁻¹ * genA⁻¹ * genB
        = ((genB : MetacyclicGroup 3 2 2 0)⁻¹ * genA * genB)⁻¹ := by group
      _ = (genA ^ 2)⁻¹ := by rw [hc]
      _ = genA := by
          apply mul_left_cancel (a := genA ^ 2)
          rw [mul_inv_cancel, ← pow_succ, ha3]
  have h1 : rcomm (genB : MetacyclicGroup 3 2 2 0) (rcomm genA genB) = genA⁻¹ := by
    rw [hab, ← rcomm_inv, hab]
  have h2 : (rcomm (rcomm (genB : MetacyclicGroup 3 2 2 0) genA) genB)⁻¹ = genA := by
    have hinner : rcomm (rcomm (genB : MetacyclicGroup 3 2 2 0) genA) genB = genA ^ 2 := by
      rw [← rcomm_inv genA genB, hab, rcomm_def, inv_inv,
        mul_assoc genA, mul_assoc genA, hconj_inv, ← sq]
    rw [hinner, inv_eq_iff_eq_inv]
    symm
    apply mul_left_cancel (a := genA)
    rw [mul_inv_cancel, ← pow_succ', ha3]
  rw [h1, h2] at hrho
  have ha2 : (genA : MetacyclicGroup 3 2 2 0) ^ 2 = 1 := by
    calc (genA : MetacyclicGroup 3 2 2 0) ^ 2 = genA * genA := sq _
      _ = genA * genA⁻¹ := by nth_rw 2 [← hrho]
      _ = 1 := mul_inv_cancel _
  have ha1 : (genA : MetacyclicGroup 3 2 2 0) = 1 := by
    calc (genA : MetacyclicGroup 3 2 2 0) = genA ^ 3 * (genA ^ 2)⁻¹ := by group
      _ = 1 := by rw [ha3, ha2, inv_one, mul_one]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let φ := lift (m := 3) (n := 2) (r := 2) (s := 0) (x := σ) (y := τ)
    (by decide) (by decide) (by decide)
  have hφa : φ genA = 1 := by rw [ha1, map_one]
  rw [lift_genA] at hφa
  exact (by decide : σ ≠ 1) hφa

end MetacyclicGroup

/-! ### 2. Rocco's Polycyclic Presentation of $\nu(H)$ (`Rocco.nu`) -/

section PolycyclicNu

/-- Relator set for Rocco's generator-level presentation of $\nu(H)$ attached to a group
presentation $\langle a_1, \dots, a_{\mathrm{len}} \mid \mathcal{R} \rangle$ with conjugation
words `conjWord i k` representing $a_i^{a_k}$. -/
@[expose] def pcNuRelSet {len : ℕ} (rels : Set (FreeGroup (Fin len)))
    (conjWord : Fin len → Fin len → FreeGroup (Fin len)) :
    Set (FreeGroup (Fin len ⊕ Fin len)) :=
  {w | (∃ r ∈ rels, w = FreeGroup.map Sum.inl r) ∨
       (∃ r ∈ rels, w = FreeGroup.map Sum.inr r) ∨
       (∃ i j k : Fin len,
          w = rconj (rcomm (FreeGroup.of (.inl i)) (FreeGroup.of (.inr j)))
              (FreeGroup.of (.inl k)) *
            (rcomm (FreeGroup.map Sum.inl (conjWord i k))
              (FreeGroup.map Sum.inr (conjWord j k)))⁻¹) ∨
       (∃ i j k : Fin len,
          w = rconj (rcomm (FreeGroup.of (.inl i)) (FreeGroup.of (.inr j)))
              (FreeGroup.of (.inr k)) *
            (rcomm (FreeGroup.map Sum.inl (conjWord i k))
              (FreeGroup.map Sum.inr (conjWord j k)))⁻¹)}

/-- Presented group $\langle a_i, b_i \mid \mathcal{R}, \mathcal{R}^\varphi,
[a_i, b_j]^{a_k} = [a_i^{a_k}, b_j^{b_k}] = [a_i, b_j]^{b_k} \rangle$ attached to a polycyclic
group presentation. -/
@[expose] def PCNuGroup {len : ℕ} (rels : Set (FreeGroup (Fin len)))
    (conjWord : Fin len → Fin len → FreeGroup (Fin len)) : Type :=
  PresentedGroup (pcNuRelSet rels conjWord)
deriving Group, Inhabited

private lemma presentedGroup_closure_range_of {α : Type*} (rels : Set (FreeGroup α)) :
    Subgroup.closure (Set.range (PresentedGroup.of (rels := rels))) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine QuotientGroup.induction_on x fun w ↦ ?_
  change PresentedGroup.mk rels w ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := rels)))
  exact FreeGroup.induction_on w (by rw [map_one]; exact Subgroup.one_mem _)
    (fun a ↦ Subgroup.subset_closure ⟨a, rfl⟩)
    (fun _ ih ↦ by rw [map_inv]; exact Subgroup.inv_mem _ ih)
    (fun _ _ ih₁ ih₂ ↦ by rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂)

/-- Canonical homomorphism from the polycyclic-style presentation `PCNuGroup rels conjWord`
onto $\nu(H)$ sending $a_i \mapsto a_i$ and $b_i \mapsto a_i^\varphi$ (`Rocco.nu`, part `(i)`). -/
def pcNuToNu {len : ℕ} (rels : Set (FreeGroup (Fin len)))
    (conjWord : Fin len → Fin len → FreeGroup (Fin len))
    (hconjWord : ∀ i k : Fin len,
      PresentedGroup.mk rels (conjWord i k) =
        rconj (PresentedGroup.of i) (PresentedGroup.of k)) :
    PCNuGroup rels conjWord →* NuGroup (PresentedGroup rels) := by
  let H := PresentedGroup rels
  let liftVal : Fin len ⊕ Fin len → NuGroup H := fun s ↦ Sum.casesOn s
    (fun i ↦ NuGroup.inlHom (PresentedGroup.of i))
    (fun i ↦ NuGroup.inrHom (PresentedGroup.of i))
  have hcomp_inl : FreeGroup.lift liftVal ∘ FreeGroup.map Sum.inl =
      NuGroup.inlHom.comp (PresentedGroup.mk rels) := by
    ext w
    change FreeGroup.lift liftVal (FreeGroup.map Sum.inl w) =
      NuGroup.inlHom (PresentedGroup.mk rels w)
    exact FreeGroup.induction_on w (by simp) (fun _ ↦ rfl)
      (fun _ ih ↦ by simp only [map_inv]; rw [ih])
      (fun _ _ ih₁ ih₂ ↦ by simp only [map_mul]; rw [ih₁, ih₂])
  have hcomp_inr : FreeGroup.lift liftVal ∘ FreeGroup.map Sum.inr =
      NuGroup.inrHom.comp (PresentedGroup.mk rels) := by
    ext w
    change FreeGroup.lift liftVal (FreeGroup.map Sum.inr w) =
      NuGroup.inrHom (PresentedGroup.mk rels w)
    exact FreeGroup.induction_on w (by simp) (fun _ ↦ rfl)
      (fun _ ih ↦ by simp only [map_inv]; rw [ih])
      (fun _ _ ih₁ ih₂ ↦ by simp only [map_mul]; rw [ih₁, ih₂])
  exact PresentedGroup.toGroup (f := liftVal) fun w hw ↦ by
    rcases hw with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨i, j, k, rfl⟩ | ⟨i, j, k, rfl⟩
    · have h1 := congrFun hcomp_inl r
      dsimp only [Function.comp_apply, MonoidHom.comp_apply] at h1
      rw [h1, PresentedGroup.one_of_mem hr, map_one]
    · have h1 := congrFun hcomp_inr r
      dsimp only [Function.comp_apply, MonoidHom.comp_apply] at h1
      rw [h1, PresentedGroup.one_of_mem hr, map_one]
    · simp only [map_mul, map_inv, map_rconj, map_rcomm, FreeGroup.lift_apply_of]
      have hci : FreeGroup.lift liftVal (FreeGroup.map Sum.inl (conjWord i k)) =
          NuGroup.inlHom (rconj (PresentedGroup.of i : H) (PresentedGroup.of k)) := by
        have h1 := congrFun hcomp_inl (conjWord i k)
        dsimp only [Function.comp_apply, MonoidHom.comp_apply] at h1
        rw [h1, hconjWord i k]
      have hcj : FreeGroup.lift liftVal (FreeGroup.map Sum.inr (conjWord j k)) =
          NuGroup.inrHom (rconj (PresentedGroup.of j : H) (PresentedGroup.of k)) := by
        have h1 := congrFun hcomp_inr (conjWord j k)
        dsimp only [Function.comp_apply, MonoidHom.comp_apply] at h1
        rw [h1, hconjWord j k]
      rw [hci, hcj, show liftVal (.inl i) = NuGroup.inlHom (PresentedGroup.of i) from rfl,
        show liftVal (.inr j) = NuGroup.inrHom (PresentedGroup.of j) from rfl,
        show liftVal (.inl k) = NuGroup.inlHom (PresentedGroup.of k) from rfl,
        ← nuComm_def, ← nuComm_def, rconj_nuComm_inl, mul_inv_cancel]
    · simp only [map_mul, map_inv, map_rconj, map_rcomm, FreeGroup.lift_apply_of]
      have hci : FreeGroup.lift liftVal (FreeGroup.map Sum.inl (conjWord i k)) =
          NuGroup.inlHom (rconj (PresentedGroup.of i : H) (PresentedGroup.of k)) := by
        have h1 := congrFun hcomp_inl (conjWord i k)
        dsimp only [Function.comp_apply, MonoidHom.comp_apply] at h1
        rw [h1, hconjWord i k]
      have hcj : FreeGroup.lift liftVal (FreeGroup.map Sum.inr (conjWord j k)) =
          NuGroup.inrHom (rconj (PresentedGroup.of j : H) (PresentedGroup.of k)) := by
        have h1 := congrFun hcomp_inr (conjWord j k)
        dsimp only [Function.comp_apply, MonoidHom.comp_apply] at h1
        rw [h1, hconjWord j k]
      rw [hci, hcj, show liftVal (.inl i) = NuGroup.inlHom (PresentedGroup.of i) from rfl,
        show liftVal (.inr j) = NuGroup.inrHom (PresentedGroup.of j) from rfl,
        show liftVal (.inr k) = NuGroup.inrHom (PresentedGroup.of k) from rfl,
        ← nuComm_def, ← nuComm_def, rconj_nuComm_inr, mul_inv_cancel]

@[simp] theorem pcNuToNu_of_inl {len : ℕ} (rels : Set (FreeGroup (Fin len)))
    (conjWord : Fin len → Fin len → FreeGroup (Fin len))
    (hconjWord : ∀ i k : Fin len,
      PresentedGroup.mk rels (conjWord i k) =
        rconj (PresentedGroup.of i) (PresentedGroup.of k))
    (i : Fin len) :
    pcNuToNu rels conjWord hconjWord (PresentedGroup.of (.inl i)) =
      NuGroup.inlHom (PresentedGroup.of i) := by
  unfold pcNuToNu
  exact PresentedGroup.toGroup.of _

@[simp] theorem pcNuToNu_of_inr {len : ℕ} (rels : Set (FreeGroup (Fin len)))
    (conjWord : Fin len → Fin len → FreeGroup (Fin len))
    (hconjWord : ∀ i k : Fin len,
      PresentedGroup.mk rels (conjWord i k) =
        rconj (PresentedGroup.of i) (PresentedGroup.of k))
    (i : Fin len) :
    pcNuToNu rels conjWord hconjWord (PresentedGroup.of (.inr i)) =
      NuGroup.inrHom (PresentedGroup.of i) := by
  unfold pcNuToNu
  exact PresentedGroup.toGroup.of _

/-- The canonical homomorphism `pcNuToNu` onto $\nu(H)$ is surjective. -/
theorem pcNuToNu_surjective {len : ℕ} (rels : Set (FreeGroup (Fin len)))
    (conjWord : Fin len → Fin len → FreeGroup (Fin len))
    (hconjWord : ∀ i k : Fin len,
      PresentedGroup.mk rels (conjWord i k) =
        rconj (PresentedGroup.of i) (PresentedGroup.of k)) :
    Function.Surjective (pcNuToNu rels conjWord hconjWord) := by
  let H := PresentedGroup rels
  let f := pcNuToNu rels conjWord hconjWord
  let R := MonoidHom.range f
  have hinl : ∀ g : H, NuGroup.inlHom g ∈ R := by
    have hle : Subgroup.closure (Set.range (PresentedGroup.of (rels := rels))) ≤
        R.comap NuGroup.inlHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨PresentedGroup.of (.inl i), rfl⟩
    rw [presentedGroup_closure_range_of rels] at hle
    exact fun g ↦ hle (Subgroup.mem_top g)
  have hinr : ∀ g : H, NuGroup.inrHom g ∈ R := by
    have hle : Subgroup.closure (Set.range (PresentedGroup.of (rels := rels))) ≤
        R.comap NuGroup.inrHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨PresentedGroup.of (.inr i), rfl⟩
    rw [presentedGroup_closure_range_of rels] at hle
    exact fun g ↦ hle (Subgroup.mem_top g)
  let φ : NuGroup H →* R :=
    NuGroup.lift
      { toFun := fun g ↦ ⟨NuGroup.inlHom g, hinl g⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul _ _ _) }
      { toFun := fun g ↦ ⟨NuGroup.inrHom g, hinr g⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul _ _ _) }
      (fun g₁ g₂ g₃ ↦ Subtype.ext (rconj_nuComm_inl g₁ g₂ g₃))
      (fun g₁ g₂ g₃ ↦ Subtype.ext (rconj_nuComm_inr g₁ g₂ g₃))
  have hcomp : R.subtype.comp φ = MonoidHom.id (NuGroup H) := by
    refine NuGroup.hom_ext (fun g ↦ ?_) (fun g ↦ ?_)
    · simp [φ]
    · simp [φ]
  intro x
  have hx : x ∈ R := by
    have hxeq : x = R.subtype (φ x) := (DFunLike.congr_fun hcomp x).symm
    rw [hxeq]
    exact (φ x).2
  exact MonoidHom.mem_range.mp hx

/-- **Rocco's generator theorem** (`Rocco.nu`, part `(ii)`): for any finite solvable group $H$
with power-conjugate generating sequence $(x_0, \dots, x_{\mathrm{len}-1})$, the subgroup
$\Upsilon(H) \le \nu(H)$ is generated by the mixed commutators $[x_i, x_j^\varphi]$. -/
theorem upsilonSubgroup_eq_closure_of_powerConjugate {H : Type*} [Group H] {len : ℕ}
    (x : Fin len → H) (m : Fin len → ℕ) (hm : ∀ i, 0 < m i)
    (hgen : Subgroup.closure (Set.range x) = ⊤)
    (hpow : ∀ i : Fin len, x i ^ m i ∈ TauCeti.generatorSuffix x ((i : ℕ) + 1))
    (hconj : ∀ i j : Fin len, i < j →
      x i * x j * (x i)⁻¹ ∈ TauCeti.generatorSuffix x ((i : ℕ) + 1)) :
    upsilonSubgroup H =
      Subgroup.closure {z : NuGroup H | ∃ i j : Fin len, nuComm (x i) (x j) = z} := by
  let U₀ := Subgroup.closure {z : NuGroup H | ∃ i j : Fin len, nuComm (x i) (x j) = z}
  apply le_antisymm
  · let U (k : ℕ) : Subgroup (NuGroup H) :=
      Subgroup.closure
        {z : NuGroup H | ∃ a ∈ TauCeti.generatorSuffix x k,
          ∃ b ∈ TauCeti.generatorSuffix x k, nuComm a b = z}
    have hdown : ∀ d : ℕ, d ≤ len → U (len - d) ≤ U₀ := by
      intro d
      induction d with
      | zero =>
        intro _
        simp only [Nat.sub_zero, U, TauCeti.generatorSuffix_self x]
        rw [Subgroup.closure_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb, nuComm_one_left]
        exact U₀.one_mem
      | succ d ih =>
        intro hd
        have hk : len - (d + 1) < len := by omega
        have hsucc : len - (d + 1) + 1 = len - d := by omega
        let k := len - (d + 1)
        let i₀ : Fin len := ⟨k, hk⟩
        have hU_succ : U (k + 1) ≤ U₀ := by
          simpa [k, hsucc] using ih (by omega)
        have : Finite (TauCeti.generatorSuffix x (k + 1)) :=
          PaperLib.GroupTheory.Presentation.finite_generatorSuffix_of_power_conjugate
            x m hm hpow hconj (k + 1)
        have hnorm : x i₀ ∈ Subgroup.normalizer (TauCeti.generatorSuffix x (k + 1)) := by
          refine TauCeti.mem_normalizer_generatorSuffix x (k + 1) fun j hj ↦ ?_
          have hij : i₀ < j := Fin.lt_def.mpr (by dsimp [i₀]; omega)
          exact hconj i₀ j hij
        have hnorm_inv : (x i₀)⁻¹ ∈ Subgroup.normalizer (TauCeti.generatorSuffix x (k + 1)) :=
          Subgroup.inv_mem _ hnorm
        have hrconj_mem : ∀ s ∈ TauCeti.generatorSuffix x (k + 1),
            rconj s (x i₀) ∈ TauCeti.generatorSuffix x (k + 1) ∧
            rconj s (x i₀)⁻¹ ∈ TauCeti.generatorSuffix x (k + 1) := fun s hs ↦ by
          refine ⟨?_, ?_⟩
          · simpa [rconj_def] using (Subgroup.mem_normalizer_iff.mp hnorm_inv s).mp hs
          · simpa [rconj_def] using (Subgroup.mem_normalizer_iff.mp hnorm s).mp hs
        have hrconj_inner : ∀ {s u : H}, s ∈ TauCeti.generatorSuffix x (k + 1) →
            u ∈ TauCeti.generatorSuffix x (k + 1) →
            rconj s u ∈ TauCeti.generatorSuffix x (k + 1) := by
          intro s u hs hu
          have h1 := Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) (Subgroup.mul_mem _ hs hu)
          simpa [rconj_def, mul_assoc] using h1
        have hsuff_step : ∀ (m₀ : ℕ) (hm₀ : m₀ < len),
            ∀ g ∈ TauCeti.generatorSuffix x m₀,
              ∃ s ∈ TauCeti.generatorSuffix x (m₀ + 1),
                ∃ α : ℤ, g = s * x ⟨m₀, hm₀⟩ ^ α := by
          intro m₀ hm₀
          let j₀ : Fin len := ⟨m₀, hm₀⟩
          have : Finite (TauCeti.generatorSuffix x (m₀ + 1)) :=
            PaperLib.GroupTheory.Presentation.finite_generatorSuffix_of_power_conjugate
              x m hm hpow hconj (m₀ + 1)
          have hnorm_j : x j₀ ∈ Subgroup.normalizer (TauCeti.generatorSuffix x (m₀ + 1)) := by
            refine TauCeti.mem_normalizer_generatorSuffix x (m₀ + 1) fun j hj ↦ ?_
            exact hconj j₀ j hj
          have hrconj_j : ∀ {s : H}, s ∈ TauCeti.generatorSuffix x (m₀ + 1) → ∀ α : ℤ,
              rconj s (x j₀ ^ α) ∈ TauCeti.generatorSuffix x (m₀ + 1) := by
            intro s hs α
            have h1 : (x j₀ ^ α)⁻¹ ∈ Subgroup.normalizer (TauCeti.generatorSuffix x (m₀ + 1)) :=
              Subgroup.inv_mem _ (Subgroup.zpow_mem _ hnorm_j α)
            simpa [rconj_def] using (Subgroup.mem_normalizer_iff.mp h1 s).mp hs
          let M₀ : Subgroup H :=
            { carrier := {g | ∃ s ∈ TauCeti.generatorSuffix x (m₀ + 1), ∃ α : ℤ, g = s * x j₀ ^ α}
              one_mem' := ⟨1, Subgroup.one_mem _, 0, by simp⟩
              mul_mem' := fun {g₁ g₂} ⟨s₁, hs₁, α₁, hg₁⟩ ⟨s₂, hs₂, α₂, hg₂⟩ ↦ by
                refine ⟨s₁ * rconj s₂ (x j₀ ^ (-α₁)),
                  Subgroup.mul_mem _ hs₁ (hrconj_j hs₂ (-α₁)), α₁ + α₂, ?_⟩
                rw [hg₁, hg₂, zpow_add]
                simp [rconj_def, mul_assoc]
              inv_mem' := fun {g} ⟨s, hs, α, hg⟩ ↦ by
                refine ⟨rconj s⁻¹ (x j₀ ^ α), hrconj_j (Subgroup.inv_mem _ hs) α, -α, ?_⟩
                rw [hg, mul_inv_rev]
                simp [rconj_def, mul_assoc] }
          have hle : TauCeti.generatorSuffix x m₀ ≤ M₀ := by
            rw [PaperLib.GroupTheory.Presentation.generatorSuffix_eq_sup_zpowers x j₀]
            refine sup_le (fun s hs ↦ ⟨s, hs, 0, by simp⟩) ?_
            rw [Subgroup.zpowers_le]
            exact ⟨1, Subgroup.one_mem _, 1, by simp⟩
          exact fun g hg ↦ hle hg
        have hcross_one : ∀ s ∈ TauCeti.generatorSuffix x (k + 1),
            nuComm s (x i₀) ∈ U₀ ∧ nuComm (x i₀) s ∈ U₀ := by
          have hind_suff : ∀ t : ℕ, ∀ m₀ : ℕ, k + 1 ≤ m₀ → m₀ + t = len →
              ∀ s ∈ TauCeti.generatorSuffix x m₀, nuComm s (x i₀) ∈ U₀ ∧ nuComm (x i₀) s ∈ U₀ := by
            intro t
            induction t with
            | zero =>
              intro m₀ _ hm₀ s hs
              rw [Nat.add_zero] at hm₀
              subst hm₀
              rw [TauCeti.generatorSuffix_self] at hs
              rw [Subgroup.mem_bot.mp hs]
              exact ⟨by simp [U₀.one_mem], by simp [U₀.one_mem]⟩
            | succ t iht =>
              intro m₀ hkm₀ hm₀ g hg
              have hm₀_lt : m₀ < len := by omega
              let j₀ : Fin len := ⟨m₀, hm₀_lt⟩
              have : Finite (TauCeti.generatorSuffix x (m₀ + 1)) :=
                PaperLib.GroupTheory.Presentation.finite_generatorSuffix_of_power_conjugate
                  x m hm hpow hconj (m₀ + 1)
              have hnorm_j : x j₀ ∈ Subgroup.normalizer (TauCeti.generatorSuffix x (m₀ + 1)) :=
                TauCeti.mem_normalizer_generatorSuffix x (m₀ + 1) (fun j hj ↦ hconj j₀ j hj)
              have hrconj_j : ∀ {s : H}, s ∈ TauCeti.generatorSuffix x (m₀ + 1) → ∀ α : ℤ,
                  rconj s (x j₀ ^ α) ∈ TauCeti.generatorSuffix x (m₀ + 1) := by
                intro s hs α
                have h1 : (x j₀ ^ α)⁻¹ ∈
                    Subgroup.normalizer (TauCeti.generatorSuffix x (m₀ + 1)) :=
                  Subgroup.inv_mem _ (Subgroup.zpow_mem _ hnorm_j α)
                simpa [rconj_def] using (Subgroup.mem_normalizer_iff.mp h1 s).mp hs
              have hxj_norm : rconj (x j₀) (x i₀) ∈ TauCeti.generatorSuffix x (k + 1) ∧
                  rconj (x j₀) (x i₀)⁻¹ ∈ TauCeti.generatorSuffix x (k + 1) :=
                hrconj_mem (x j₀) (TauCeti.apply_mem_generatorSuffix x j₀ hkm₀)
              have hrconj_j_zpow : ∀ a b : ℤ, rconj (x j₀ ^ a) (x j₀ ^ b) = x j₀ ^ a :=
                fun a b ↦ by
                  rw [rconj_def, ← zpow_neg, ← zpow_add, ← zpow_add]
                  congr 1
                  omega
              have hgen_zpow : ∀ α : ℤ,
                  nuComm (x j₀ ^ α) (x i₀) ∈ U₀ ∧ nuComm (x i₀) (x j₀ ^ α) ∈ U₀ := by
                intro α
                let Q : AddSubgroup ℤ :=
                  { carrier :=
                      {α | nuComm (x j₀ ^ α) (x i₀) ∈ U₀ ∧ nuComm (x i₀) (x j₀ ^ α) ∈ U₀}
                    zero_mem' := ⟨by simp [U₀.one_mem], by simp [U₀.one_mem]⟩
                    add_mem' := fun {a b} ⟨haL, haR⟩ ⟨hbL, hbR⟩ ↦ by
                      let c := (x j₀ ^ b)⁻¹ * rconj (x j₀ ^ b) (x i₀)⁻¹
                      have hc : c ∈ TauCeti.generatorSuffix x (k + 1) :=
                        Subgroup.mul_mem _
                          (Subgroup.inv_mem _ (Subgroup.zpow_mem _
                            (TauCeti.apply_mem_generatorSuffix x j₀ hkm₀) b))
                          (by rw [rconj_zpow_left]; exact Subgroup.zpow_mem _ hxj_norm.2 b)
                      have hconj_x : rconj (x i₀) (x j₀ ^ b) = c * x i₀ := by
                        simp [c, rconj_def, mul_assoc]
                      have hr_a : rconj (x j₀ ^ a) (x i₀) ∈ TauCeti.generatorSuffix x (k + 1) := by
                        rw [rconj_zpow_left]
                        exact Subgroup.zpow_mem _ hxj_norm.1 a
                      refine ⟨?_, ?_⟩
                      · change nuComm (x j₀ ^ (a + b)) (x i₀) ∈ U₀
                        rw [zpow_add, nuComm_mul_left, hrconj_j_zpow, hconj_x, nuComm_mul_right]
                        exact U₀.mul_mem
                          (U₀.mul_mem haL
                            (hU_succ (Subgroup.subset_closure
                              ⟨_, hr_a, _, (hrconj_mem c hc).1, rfl⟩)))
                          hbL
                      · change nuComm (x i₀) (x j₀ ^ (a + b)) ∈ U₀
                        rw [zpow_add, nuComm_mul_right, hrconj_j_zpow, hconj_x, nuComm_mul_left]
                        exact U₀.mul_mem hbR
                          (U₀.mul_mem
                            (hU_succ (Subgroup.subset_closure
                              ⟨_, (hrconj_mem c hc).1, _, hr_a, rfl⟩))
                            haR)
                    neg_mem' := fun {a} ⟨haL, haR⟩ ↦ by
                      let c := x j₀ ^ a * rconj (x j₀ ^ (-a)) (x i₀)⁻¹
                      have hc : c ∈ TauCeti.generatorSuffix x (k + 1) :=
                        Subgroup.mul_mem _
                          (Subgroup.zpow_mem _ (TauCeti.apply_mem_generatorSuffix x j₀ hkm₀) a)
                          (by rw [rconj_zpow_left]; exact Subgroup.zpow_mem _ hxj_norm.2 (-a))
                      have hconj_x : rconj (x i₀) (x j₀ ^ (-a)) = c * x i₀ := by
                        simp [c, rconj_def, mul_assoc]
                      have hr_a : rconj (x j₀ ^ a) (x i₀) ∈ TauCeti.generatorSuffix x (k + 1) := by
                        rw [rconj_zpow_left]
                        exact Subgroup.zpow_mem _ hxj_norm.1 a
                      refine ⟨?_, ?_⟩
                      · change nuComm (x j₀ ^ (-a)) (x i₀) ∈ U₀
                        have h0 := nuComm_mul_left (x j₀ ^ a) (x j₀ ^ (-a)) (x i₀)
                        rw [← zpow_add, add_neg_cancel, zpow_zero, nuComm_one_left,
                          hrconj_j_zpow, hconj_x, nuComm_mul_right] at h0
                        have heq : nuComm (x j₀ ^ (-a)) (x i₀) =
                            (nuComm (x j₀ ^ a) (x i₀) *
                              nuComm (rconj (x j₀ ^ a) (x i₀)) (rconj c (x i₀)))⁻¹ :=
                          eq_inv_of_mul_eq_one_right h0.symm
                        rw [heq]
                        exact U₀.inv_mem (U₀.mul_mem haL
                          (hU_succ (Subgroup.subset_closure
                            ⟨_, hr_a, _, (hrconj_mem c hc).1, rfl⟩)))
                      · change nuComm (x i₀) (x j₀ ^ (-a)) ∈ U₀
                        have h0 := nuComm_mul_right (x i₀) (x j₀ ^ a) (x j₀ ^ (-a))
                        rw [← zpow_add, add_neg_cancel, zpow_zero, nuComm_one_right,
                          hrconj_j_zpow, hconj_x, nuComm_mul_left] at h0
                        have heq : nuComm (x i₀) (x j₀ ^ (-a)) =
                            (nuComm (rconj c (x i₀)) (rconj (x j₀ ^ a) (x i₀)) *
                              nuComm (x i₀) (x j₀ ^ a))⁻¹ :=
                          eq_inv_of_mul_eq_one_left h0.symm
                        rw [heq]
                        exact U₀.inv_mem (U₀.mul_mem
                          (hU_succ (Subgroup.subset_closure
                            ⟨_, (hrconj_mem c hc).1, _, hr_a, rfl⟩))
                          haR) }
                have h1 : (1 : ℤ) ∈ Q := by
                  change nuComm (x j₀ ^ (1 : ℤ)) (x i₀) ∈ U₀ ∧
                    nuComm (x i₀) (x j₀ ^ (1 : ℤ)) ∈ U₀
                  rw [zpow_one]
                  exact ⟨Subgroup.subset_closure ⟨j₀, i₀, rfl⟩,
                    Subgroup.subset_closure ⟨i₀, j₀, rfl⟩⟩
                have htop : Q = ⊤ := by
                  rw [eq_top_iff]
                  intro n _
                  exact (AddSubgroup.zmultiples_le.mpr h1)
                    (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, mul_one n⟩)
                exact (htop ▸ AddSubgroup.mem_top α : α ∈ Q)
              obtain ⟨s, hs, α, hg_eq⟩ := hsuff_step m₀ hm₀_lt g hg
              change g = s * x j₀ ^ α at hg_eq
              rw [hg_eq]
              obtain ⟨haL, haR⟩ := hgen_zpow α
              have hle_sub : ∀ d : ℕ, d ≤ m₀ - k →
                  TauCeti.generatorSuffix x (k + 1 + d) ≤
                    TauCeti.generatorSuffix x (k + 1) := by
                intro d hd
                induction d with
                | zero => simp
                | succ d ih =>
                  refine le_trans ?_ (ih (by omega))
                  rw [PaperLib.GroupTheory.Presentation.generatorSuffix_eq_sup_zpowers
                    x ⟨k + 1 + d, by omega⟩]
                  exact le_sup_left
              have heq_idx : k + 1 + (m₀ - k) = m₀ + 1 := by omega
              have hs_conj_mem : rconj s (x j₀ ^ α) ∈ TauCeti.generatorSuffix x (m₀ + 1) :=
                hrconj_j hs α
              obtain ⟨hsL, hsR⟩ := iht (m₀ + 1) (by omega) (by omega)
                (rconj s (x j₀ ^ α)) hs_conj_mem
              let c := (x j₀ ^ α)⁻¹ * rconj (x j₀ ^ α) (x i₀)⁻¹
              have hc : c ∈ TauCeti.generatorSuffix x (k + 1) :=
                Subgroup.mul_mem _
                  (Subgroup.inv_mem _ (Subgroup.zpow_mem _
                    (TauCeti.apply_mem_generatorSuffix x j₀ hkm₀) α))
                  (by rw [rconj_zpow_left]; exact Subgroup.zpow_mem _ hxj_norm.2 α)
              have hconj_x : rconj (x i₀) (x j₀ ^ α) = c * x i₀ := by
                simp [c, rconj_def, mul_assoc]
              have hr_s : rconj (rconj s (x j₀ ^ α)) (x i₀) ∈ TauCeti.generatorSuffix x (k + 1) :=
                (hrconj_mem _ (hle_sub (m₀ - k) le_rfl (heq_idx ▸ hs_conj_mem))).1
              refine ⟨?_, ?_⟩
              · rw [nuComm_mul_left, hconj_x, nuComm_mul_right]
                exact U₀.mul_mem
                  (U₀.mul_mem hsL (hU_succ (Subgroup.subset_closure
                    ⟨_, hr_s, _, (hrconj_mem c hc).1, rfl⟩)))
                  haL
              · rw [nuComm_mul_right, hconj_x, nuComm_mul_left]
                exact U₀.mul_mem haR
                  (U₀.mul_mem (hU_succ (Subgroup.subset_closure
                    ⟨_, (hrconj_mem c hc).1, _, hr_s, rfl⟩)) hsR)
          exact hind_suff (len - (k + 1)) (k + 1) le_rfl (by omega)
        have hrconj_zpow : ∀ {s : H}, s ∈ TauCeti.generatorSuffix x (k + 1) → ∀ α : ℤ,
            rconj s (x i₀ ^ α) ∈ TauCeti.generatorSuffix x (k + 1) := by
          intro s hs α
          let Q : AddSubgroup ℤ :=
            { carrier := {α | ∀ s ∈ TauCeti.generatorSuffix x (k + 1),
                rconj s (x i₀ ^ α) ∈ TauCeti.generatorSuffix x (k + 1)}
              zero_mem' := fun s hs ↦ by simpa using hs
              add_mem' := fun {a b} ha hb s hs ↦ by
                change rconj s (x i₀ ^ (a + b)) ∈ TauCeti.generatorSuffix x (k + 1)
                rw [zpow_add, ← rconj_rconj]
                exact hb _ (ha s hs)
              neg_mem' := fun {a} ha s hs ↦ by
                change rconj s (x i₀ ^ (-a)) ∈ TauCeti.generatorSuffix x (k + 1)
                have h1 : x i₀ ^ a ∈ Subgroup.normalizer (TauCeti.generatorSuffix x (k + 1)) :=
                  Subgroup.zpow_mem _ hnorm a
                simpa [rconj_def] using (Subgroup.mem_normalizer_iff.mp h1 s).mp hs }
          have h1 : (1 : ℤ) ∈ Q := fun s hs ↦ by simpa using (hrconj_mem s hs).1
          have htop : Q = ⊤ := by
            rw [eq_top_iff]
            intro n _
            have hle : AddSubgroup.zmultiples (1 : ℤ) ≤ Q :=
              AddSubgroup.zmultiples_le.mpr h1
            exact hle (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, mul_one n⟩)
          exact (htop ▸ AddSubgroup.mem_top α : α ∈ Q) s hs
        have hrconj_x_zpow : ∀ a b : ℤ, rconj (x i₀ ^ a) (x i₀ ^ b) = x i₀ ^ a := fun a b ↦ by
          rw [rconj_def, ← zpow_neg, ← zpow_add, ← zpow_add]
          congr 1
          omega
        have hrconj_1x : ∀ b : ℤ, rconj (x i₀) (x i₀ ^ b) = x i₀ := fun b ↦ by
          simpa using hrconj_x_zpow 1 b
        have hcross_zpow : ∀ (α : ℤ) {s : H}, s ∈ TauCeti.generatorSuffix x (k + 1) →
            nuComm s (x i₀ ^ α) ∈ U₀ ∧ nuComm (x i₀ ^ α) s ∈ U₀ := by
          intro α
          let Q : AddSubgroup ℤ :=
            { carrier := {α | ∀ s ∈ TauCeti.generatorSuffix x (k + 1),
                nuComm s (x i₀ ^ α) ∈ U₀ ∧ nuComm (x i₀ ^ α) s ∈ U₀}
              zero_mem' := fun s _ ↦ ⟨by simp [U₀.one_mem], by simp [U₀.one_mem]⟩
              add_mem' := fun {a b} ha hb s hs ↦ by
                refine ⟨?_, ?_⟩
                · change nuComm s (x i₀ ^ (a + b)) ∈ U₀
                  rw [zpow_add, nuComm_mul_right, hrconj_x_zpow]
                  exact U₀.mul_mem (hb s hs).1 (ha _ (hrconj_zpow hs b)).1
                · change nuComm (x i₀ ^ (a + b)) s ∈ U₀
                  rw [zpow_add, nuComm_mul_left, hrconj_x_zpow]
                  exact U₀.mul_mem (ha _ (hrconj_zpow hs b)).2 (hb s hs).2
              neg_mem' := fun {a} ha s hs ↦ by
                refine ⟨?_, ?_⟩
                · change nuComm s (x i₀ ^ (-a)) ∈ U₀
                  have h' := nuComm_mul_right (rconj s (x i₀ ^ (-a))) (x i₀ ^ (-a)) (x i₀ ^ a)
                  rw [← zpow_add, neg_add_cancel, zpow_zero, nuComm_one_right,
                    hrconj_x_zpow, rconj_rconj, ← zpow_add, neg_add_cancel,
                    zpow_zero, rconj_one_right] at h'
                  rw [eq_inv_of_mul_eq_one_right h'.symm]
                  exact U₀.inv_mem (ha _ (hrconj_zpow hs (-a))).1
                · change nuComm (x i₀ ^ (-a)) s ∈ U₀
                  have h' := nuComm_mul_left (x i₀ ^ (-a)) (x i₀ ^ a) (rconj s (x i₀ ^ (-a)))
                  rw [← zpow_add, neg_add_cancel, zpow_zero, nuComm_one_left,
                    hrconj_x_zpow, rconj_rconj, ← zpow_add, neg_add_cancel,
                    zpow_zero, rconj_one_right] at h'
                  rw [eq_inv_of_mul_eq_one_left h'.symm]
                  exact U₀.inv_mem (ha _ (hrconj_zpow hs (-a))).2 }
          have h1 : (1 : ℤ) ∈ Q := fun s hs ↦ by simpa using hcross_one s hs
          have htop : Q = ⊤ := by
            rw [eq_top_iff]
            intro n _
            have hle : AddSubgroup.zmultiples (1 : ℤ) ≤ Q :=
              AddSubgroup.zmultiples_le.mpr h1
            exact hle (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, mul_one n⟩)
          exact (htop ▸ AddSubgroup.mem_top α : α ∈ Q)
        have hself_zpow : ∀ α β : ℤ, nuComm (x i₀ ^ α) (x i₀ ^ β) ∈ U₀ := by
          have hself1 : ∀ α : ℤ, nuComm (x i₀ ^ α) (x i₀) ∈ U₀ := by
            intro α
            let Q₁ : AddSubgroup ℤ :=
              { carrier := {α | nuComm (x i₀ ^ α) (x i₀) ∈ U₀}
                zero_mem' := by simp [U₀.one_mem]
                add_mem' := fun {a b} ha hb ↦ by
                  change nuComm (x i₀ ^ (a + b)) (x i₀) ∈ U₀
                  rw [zpow_add, nuComm_mul_left, hrconj_x_zpow, hrconj_1x]
                  exact U₀.mul_mem ha hb
                neg_mem' := fun {a} ha ↦ by
                  change nuComm (x i₀ ^ (-a)) (x i₀) ∈ U₀
                  have h' := nuComm_mul_left (x i₀ ^ (-a)) (x i₀ ^ a) (x i₀)
                  rw [← zpow_add, neg_add_cancel, zpow_zero, nuComm_one_left,
                    hrconj_x_zpow, hrconj_1x] at h'
                  rw [eq_inv_of_mul_eq_one_left h'.symm]
                  exact U₀.inv_mem ha }
            have h1 : (1 : ℤ) ∈ Q₁ := by
              change nuComm (x i₀ ^ (1 : ℤ)) (x i₀) ∈ U₀
              rw [zpow_one]
              exact Subgroup.subset_closure ⟨i₀, i₀, rfl⟩
            have htop : Q₁ = ⊤ := by
              rw [eq_top_iff]
              intro n _
              exact (AddSubgroup.zmultiples_le.mpr h1)
                (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, mul_one n⟩)
            exact (htop ▸ AddSubgroup.mem_top α : α ∈ Q₁)
          intro α β
          let Q₂ : AddSubgroup ℤ :=
            { carrier := {β | nuComm (x i₀ ^ α) (x i₀ ^ β) ∈ U₀}
              zero_mem' := by simp [U₀.one_mem]
              add_mem' := fun {a b} ha hb ↦ by
                change nuComm (x i₀ ^ α) (x i₀ ^ (a + b)) ∈ U₀
                rw [zpow_add, nuComm_mul_right, hrconj_x_zpow, hrconj_x_zpow]
                exact U₀.mul_mem hb ha
              neg_mem' := fun {a} ha ↦ by
                change nuComm (x i₀ ^ α) (x i₀ ^ (-a)) ∈ U₀
                have h' := nuComm_mul_right (x i₀ ^ α) (x i₀ ^ (-a)) (x i₀ ^ a)
                rw [← zpow_add, neg_add_cancel, zpow_zero, nuComm_one_right,
                  hrconj_x_zpow, hrconj_x_zpow] at h'
                rw [eq_inv_of_mul_eq_one_right h'.symm]
                exact U₀.inv_mem ha }
          have h1 : (1 : ℤ) ∈ Q₂ := by
            change nuComm (x i₀ ^ α) (x i₀ ^ (1 : ℤ)) ∈ U₀
            rw [zpow_one]
            exact hself1 α
          have htop : Q₂ = ⊤ := by
            rw [eq_top_iff]
            intro n _
            exact (AddSubgroup.zmultiples_le.mpr h1)
              (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, mul_one n⟩)
          exact (htop ▸ AddSubgroup.mem_top β : β ∈ Q₂)
        rw [Subgroup.closure_le]
        rintro _ ⟨g, hg, h, hh, rfl⟩
        obtain ⟨s₁, hs₁, α, hg_eq⟩ := hsuff_step k hk g hg
        obtain ⟨s₂, hs₂, β, hh_eq⟩ := hsuff_step k hk h hh
        change g = s₁ * x i₀ ^ α at hg_eq
        change h = s₂ * x i₀ ^ β at hh_eq
        rw [hg_eq, hh_eq, nuComm_mul_right]
        have hstep1 : nuComm (s₁ * x i₀ ^ α) (x i₀ ^ β) ∈ U₀ := by
          rw [nuComm_mul_left, hrconj_x_zpow]
          exact U₀.mul_mem (hcross_zpow β (hrconj_zpow hs₁ α)).1 (hself_zpow α β)
        have hstep2 : nuComm (rconj (s₁ * x i₀ ^ α) (x i₀ ^ β)) (rconj s₂ (x i₀ ^ β)) ∈ U₀ := by
          rw [rconj_mul_left, hrconj_x_zpow, nuComm_mul_left]
          have t1 : nuComm (rconj (rconj s₁ (x i₀ ^ β)) (x i₀ ^ α))
              (rconj (rconj s₂ (x i₀ ^ β)) (x i₀ ^ α)) ∈ U₀ :=
            hU_succ (Subgroup.subset_closure
              ⟨rconj (rconj s₁ (x i₀ ^ β)) (x i₀ ^ α), hrconj_zpow (hrconj_zpow hs₁ β) α,
               rconj (rconj s₂ (x i₀ ^ β)) (x i₀ ^ α), hrconj_zpow (hrconj_zpow hs₂ β) α, rfl⟩)
          exact U₀.mul_mem t1 (hcross_zpow α (hrconj_zpow hs₂ β)).2
        exact U₀.mul_mem hstep1 hstep2
    have h0 : U 0 ≤ U₀ := by simpa using hdown len le_rfl
    have htop : U 0 = upsilonSubgroup H := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro _ ⟨a, _, b, _, rfl⟩
        exact nuComm_mem_upsilonSubgroup a b
      · rw [upsilonSubgroup_def, Subgroup.closure_le]
        rintro _ ⟨a, b, rfl⟩
        have ha : a ∈ TauCeti.generatorSuffix x 0 := by
          rw [TauCeti.generatorSuffix_zero, hgen]
          exact Subgroup.mem_top a
        have hb : b ∈ TauCeti.generatorSuffix x 0 := by
          rw [TauCeti.generatorSuffix_zero, hgen]
          exact Subgroup.mem_top b
        exact Subgroup.subset_closure ⟨a, ha, b, hb, rfl⟩
    exact htop ▸ h0
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, j, rfl⟩
    exact nuComm_mem_upsilonSubgroup (x i) (x j)

end PolycyclicNu

/-! ### 3. Corollary 3.5 (`cor:poly:nu`) and Remark 3.6 (`rem:delta`) for Metacyclic Groups -/

section MetacyclicCorollaries

/-- Relator set on 4 generators $0 \mapsto a, 1 \mapsto b, 2 \mapsto a^\varphi, 3 \mapsto b^\varphi$
for $\nu(G) = \langle a, b, a^\varphi, b^\varphi \mid \mathcal{R}, \mathcal{R}^\varphi,
\mathcal{W} \rangle$ on $G = g(a, b; m, n, r, s)$. -/
@[expose] def metacyclicNuRelSet (m n r s : ℕ) : Set (FreeGroup (Fin 4)) :=
  let a : FreeGroup (Fin 4) := FreeGroup.of 0
  let b : FreeGroup (Fin 4) := FreeGroup.of 1
  let af : FreeGroup (Fin 4) := FreeGroup.of 2
  let bf : FreeGroup (Fin 4) := FreeGroup.of 3
  -- R: defining relations of G
  {a ^ m,
   b ^ n * (a ^ s)⁻¹,
   rconj a b * (a ^ r)⁻¹,
   -- R^φ: defining relations of G^φ
   af ^ m,
   bf ^ n * (af ^ s)⁻¹,
   rconj af bf * (af ^ r)⁻¹,
   -- W: conjugation action of {a, b, a^φ, b^φ} on {[a,a^φ], [a,b^φ], [b,a^φ], [b,b^φ]}
   rconj (rcomm a af) a * (rcomm a af)⁻¹,
   rconj (rcomm a af) af * (rcomm a af)⁻¹,
   rconj (rcomm a af) b * (rcomm (rconj a b) (rconj af bf))⁻¹,
   rconj (rcomm a af) bf * (rcomm (rconj a b) (rconj af bf))⁻¹,
   rconj (rcomm a bf) a * (rcomm a (rconj bf af))⁻¹,
   rconj (rcomm a bf) af * (rcomm a (rconj bf af))⁻¹,
   rconj (rcomm a bf) b * (rcomm (rconj a b) bf)⁻¹,
   rconj (rcomm a bf) bf * (rcomm (rconj a b) bf)⁻¹,
   rconj (rcomm b af) a * (rcomm (rconj b a) af)⁻¹,
   rconj (rcomm b af) af * (rcomm (rconj b a) af)⁻¹,
   rconj (rcomm b af) b * (rcomm b (rconj af bf))⁻¹,
   rconj (rcomm b af) bf * (rcomm b (rconj af bf))⁻¹,
   rconj (rcomm b bf) a * (rcomm (rconj b a) (rconj bf af))⁻¹,
   rconj (rcomm b bf) af * (rcomm (rconj b a) (rconj bf af))⁻¹,
   rconj (rcomm b bf) b * (rcomm b bf)⁻¹,
   rconj (rcomm b bf) bf * (rcomm b bf)⁻¹}

/-- Definitional unfolding of `metacyclicNuRelSet`. -/
theorem metacyclicNuRelSet_def (m n r s : ℕ) :
    metacyclicNuRelSet m n r s =
      let a : FreeGroup (Fin 4) := FreeGroup.of 0
      let b : FreeGroup (Fin 4) := FreeGroup.of 1
      let af : FreeGroup (Fin 4) := FreeGroup.of 2
      let bf : FreeGroup (Fin 4) := FreeGroup.of 3
      {a ^ m,
       b ^ n * (a ^ s)⁻¹,
       rconj a b * (a ^ r)⁻¹,
       af ^ m,
       bf ^ n * (af ^ s)⁻¹,
       rconj af bf * (af ^ r)⁻¹,
       rconj (rcomm a af) a * (rcomm a af)⁻¹,
       rconj (rcomm a af) af * (rcomm a af)⁻¹,
       rconj (rcomm a af) b * (rcomm (rconj a b) (rconj af bf))⁻¹,
       rconj (rcomm a af) bf * (rcomm (rconj a b) (rconj af bf))⁻¹,
       rconj (rcomm a bf) a * (rcomm a (rconj bf af))⁻¹,
       rconj (rcomm a bf) af * (rcomm a (rconj bf af))⁻¹,
       rconj (rcomm a bf) b * (rcomm (rconj a b) bf)⁻¹,
       rconj (rcomm a bf) bf * (rcomm (rconj a b) bf)⁻¹,
       rconj (rcomm b af) a * (rcomm (rconj b a) af)⁻¹,
       rconj (rcomm b af) af * (rcomm (rconj b a) af)⁻¹,
       rconj (rcomm b af) b * (rcomm b (rconj af bf))⁻¹,
       rconj (rcomm b af) bf * (rcomm b (rconj af bf))⁻¹,
       rconj (rcomm b bf) a * (rcomm (rconj b a) (rconj bf af))⁻¹,
       rconj (rcomm b bf) af * (rcomm (rconj b a) (rconj bf af))⁻¹,
       rconj (rcomm b bf) b * (rcomm b bf)⁻¹,
       rconj (rcomm b bf) bf * (rcomm b bf)⁻¹} := rfl

/-- The 4-generator presented group $\langle a, b, a^\varphi, b^\varphi \mid \mathcal{R},
\mathcal{R}^\varphi, \mathcal{W} \rangle$ for $G = g(a, b; m, n, r, s)$. -/
@[expose] def MetacyclicNuGroup (m n r s : ℕ) : Type :=
  PresentedGroup (metacyclicNuRelSet m n r s)
deriving Group, Inhabited

/-- Finite metacyclic group $g(a, b; m, n, r, s)$ is generated by $\{a, b\}$. -/
theorem metacyclicGroup_closure_genA_genB (m n r s : ℕ) :
    Subgroup.closure
      ({MetacyclicGroup.genA, MetacyclicGroup.genB} : Set (MetacyclicGroup m n r s)) = ⊤ := by
  let G := MetacyclicGroup m n r s
  let S : Subgroup G := Subgroup.closure {MetacyclicGroup.genA, MetacyclicGroup.genB}
  let φ : G →* S := MetacyclicGroup.lift
    ⟨MetacyclicGroup.genA, Subgroup.subset_closure (by simp)⟩
    ⟨MetacyclicGroup.genB, Subgroup.subset_closure (by simp)⟩
    (Subtype.ext MetacyclicGroup.genA_pow_m)
    (Subtype.ext MetacyclicGroup.genB_pow_n)
    (Subtype.ext MetacyclicGroup.conj_genA_genB)
  have hcomp : S.subtype.comp φ = MonoidHom.id G := by
    refine MetacyclicGroup.hom_ext ?_ ?_
    · simp [φ]; rfl
    · simp [φ]; rfl
  rw [eq_top_iff]
  intro g _
  have hg : g = S.subtype (φ g) := (DFunLike.congr_fun hcomp g).symm
  rw [hg]
  exact (φ g).2

/-- Canonical homomorphism from the 4-generator group
$\langle a, b, a^\varphi, b^\varphi \mid \mathcal{R}, \mathcal{R}^\varphi, \mathcal{W} \rangle$
(`MetacyclicNuGroup m n r s`) onto $\nu(g(a, b; m, n, r, s))$ (`cor:poly:nu`). -/
def metacyclicNuToNu (m n r s : ℕ) :
    MetacyclicNuGroup m n r s →* NuGroup (MetacyclicGroup m n r s) := by
  let G := MetacyclicGroup m n r s
  let vals : Fin 4 → NuGroup G :=
    ![NuGroup.inlHom MetacyclicGroup.genA,
      NuGroup.inlHom MetacyclicGroup.genB,
      NuGroup.inrHom MetacyclicGroup.genA,
      NuGroup.inrHom MetacyclicGroup.genB]
  have hrels_to : ∀ w ∈ metacyclicNuRelSet m n r s, FreeGroup.lift vals w = 1 := by
    have hval0 : FreeGroup.lift vals (FreeGroup.of (0 : Fin 4)) =
        NuGroup.inlHom (MetacyclicGroup.genA : G) := by simp [vals]
    have hval1 : FreeGroup.lift vals (FreeGroup.of (1 : Fin 4)) =
        NuGroup.inlHom (MetacyclicGroup.genB : G) := by simp [vals]
    have hval2 : FreeGroup.lift vals (FreeGroup.of (2 : Fin 4)) =
        NuGroup.inrHom (MetacyclicGroup.genA : G) := by simp [vals]
    have hval3 : FreeGroup.lift vals (FreeGroup.of (3 : Fin 4)) =
        NuGroup.inrHom (MetacyclicGroup.genB : G) := by simp [vals]
    intro w hw
    simp only [metacyclicNuRelSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [map_pow, hval0]; rw [← map_pow, MetacyclicGroup.genA_pow_m, map_one]
    · simp only [map_mul, map_inv, map_pow, hval1, hval0]
      rw [← map_pow, ← map_pow, MetacyclicGroup.genB_pow_n, mul_inv_cancel]
    · simp only [map_mul, map_inv, map_pow, map_rconj, hval0, hval1]
      rw [← map_rconj, ← map_pow, rconj_def, MetacyclicGroup.conj_genA_genB, mul_inv_cancel]
    · simp only [map_pow, hval2]; rw [← map_pow, MetacyclicGroup.genA_pow_m, map_one]
    · simp only [map_mul, map_inv, map_pow, hval3, hval2]
      rw [← map_pow, ← map_pow, MetacyclicGroup.genB_pow_n, mul_inv_cancel]
    · simp only [map_mul, map_inv, map_pow, map_rconj, hval2, hval3]
      rw [← map_rconj, ← map_pow, rconj_def, MetacyclicGroup.conj_genA_genB, mul_inv_cancel]
    all_goals
      simp only [map_mul, map_inv, map_rconj, map_rcomm, hval0, hval1, hval2, hval3]
      simp only [← nuComm_def, ← map_rconj, rconj_nuComm_inl, rconj_nuComm_inr, rconj_self,
        mul_inv_cancel]
  exact PresentedGroup.toGroup (f := vals) hrels_to

@[simp] theorem metacyclicNuToNu_of_zero (m n r s : ℕ) :
    metacyclicNuToNu m n r s (PresentedGroup.of (0 : Fin 4)) =
      NuGroup.inlHom (MetacyclicGroup.genA : MetacyclicGroup m n r s) := by
  unfold metacyclicNuToNu; exact PresentedGroup.toGroup.of _

@[simp] theorem metacyclicNuToNu_of_one (m n r s : ℕ) :
    metacyclicNuToNu m n r s (PresentedGroup.of (1 : Fin 4)) =
      NuGroup.inlHom (MetacyclicGroup.genB : MetacyclicGroup m n r s) := by
  unfold metacyclicNuToNu; exact PresentedGroup.toGroup.of _

@[simp] theorem metacyclicNuToNu_of_two (m n r s : ℕ) :
    metacyclicNuToNu m n r s (PresentedGroup.of (2 : Fin 4)) =
      NuGroup.inrHom (MetacyclicGroup.genA : MetacyclicGroup m n r s) := by
  unfold metacyclicNuToNu; exact PresentedGroup.toGroup.of _

@[simp] theorem metacyclicNuToNu_of_three (m n r s : ℕ) :
    metacyclicNuToNu m n r s (PresentedGroup.of (3 : Fin 4)) =
      NuGroup.inrHom (MetacyclicGroup.genB : MetacyclicGroup m n r s) := by
  unfold metacyclicNuToNu; exact PresentedGroup.toGroup.of _

/-- The canonical homomorphism `metacyclicNuToNu` onto $\nu(g(a, b; m, n, r, s))$ is surjective. -/
theorem metacyclicNuToNu_surjective (m n r s : ℕ) :
    Function.Surjective (metacyclicNuToNu m n r s) := by
  let G := MetacyclicGroup m n r s
  let f := metacyclicNuToNu m n r s
  let R := MonoidHom.range f
  have hgenG := metacyclicGroup_closure_genA_genB m n r s
  have hinl : ∀ g : G, NuGroup.inlHom g ∈ R := by
    have hle : Subgroup.closure ({MetacyclicGroup.genA, MetacyclicGroup.genB} : Set G) ≤
        R.comap NuGroup.inlHom := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact ⟨PresentedGroup.of (0 : Fin 4), by
          unfold f metacyclicNuToNu; exact PresentedGroup.toGroup.of _⟩
      · exact ⟨PresentedGroup.of (1 : Fin 4), by
          unfold f metacyclicNuToNu; exact PresentedGroup.toGroup.of _⟩
    rw [hgenG] at hle
    exact fun g ↦ hle (Subgroup.mem_top g)
  have hinr : ∀ g : G, NuGroup.inrHom g ∈ R := by
    have hle : Subgroup.closure ({MetacyclicGroup.genA, MetacyclicGroup.genB} : Set G) ≤
        R.comap NuGroup.inrHom := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact ⟨PresentedGroup.of (2 : Fin 4), by
          unfold f metacyclicNuToNu; exact PresentedGroup.toGroup.of _⟩
      · exact ⟨PresentedGroup.of (3 : Fin 4), by
          unfold f metacyclicNuToNu; exact PresentedGroup.toGroup.of _⟩
    rw [hgenG] at hle
    exact fun g ↦ hle (Subgroup.mem_top g)
  let φ : NuGroup G →* R :=
    NuGroup.lift (NuGroup.inlHom.codRestrict R hinl) (NuGroup.inrHom.codRestrict R hinr)
      (fun g₁ g₂ g₃ ↦ Subtype.ext (rconj_nuComm_inl g₁ g₂ g₃))
      (fun g₁ g₂ g₃ ↦ Subtype.ext (rconj_nuComm_inr g₁ g₂ g₃))
  have hcomp : R.subtype.comp φ = MonoidHom.id (NuGroup G) := by
    refine NuGroup.hom_ext (fun g ↦ ?_) (fun g ↦ ?_)
    · simp [φ]
    · simp [φ]
  intro x
  have hx : x ∈ R := by
    have hxeq : x = R.subtype (φ x) := (DFunLike.congr_fun hcomp x).symm
    rw [hxeq]
    exact (φ x).2
  exact MonoidHom.mem_range.mp hx

/-- For any finite metacyclic group $G = g(a, b; m, n, r, s)$ ($0 < m$, $0 < n$), $\Upsilon(G)$ is
generated by the four mixed commutators $[a, a^\varphi], [a, b^\varphi], [b, a^\varphi],
[b, b^\varphi]$. -/
theorem upsilonSubgroup_metacyclic_eq_closure {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n) :
    upsilonSubgroup (MetacyclicGroup m n r s) =
      Subgroup.closure
        {nuComm MetacyclicGroup.genA MetacyclicGroup.genA,
         nuComm MetacyclicGroup.genA MetacyclicGroup.genB,
         nuComm MetacyclicGroup.genB MetacyclicGroup.genA,
         nuComm MetacyclicGroup.genB MetacyclicGroup.genB} := by
  let G := MetacyclicGroup m n r s
  let x : Fin 2 → G := ![MetacyclicGroup.genB, MetacyclicGroup.genA]
  let seq : Fin 2 → ℕ := ![n, m]
  have hgen : Subgroup.closure (Set.range x) = ⊤ := by
    have hrange : Set.range x =
        ({MetacyclicGroup.genA, MetacyclicGroup.genB} : Set G) := by
      ext g
      simp only [Set.mem_range, Fin.exists_fin_two, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hrange]
    exact metacyclicGroup_closure_genA_genB m n r s
  have hpow : ∀ i : Fin 2, x i ^ seq i ∈ TauCeti.generatorSuffix x ((i : ℕ) + 1) := by
    intro i
    fin_cases i
    · dsimp [x, seq]
      rw [MetacyclicGroup.genB_pow_n]
      exact Subgroup.pow_mem _
        (TauCeti.apply_mem_generatorSuffix x (1 : Fin 2) (by decide : 1 ≤ ((1 : Fin 2) : ℕ))) s
    · dsimp [x, seq]
      rw [MetacyclicGroup.genA_pow_m, TauCeti.generatorSuffix_self]
      exact Subgroup.one_mem _
  have hconj : ∀ i j : Fin 2, i < j →
      x i * x j * (x i)⁻¹ ∈ TauCeti.generatorSuffix x ((i : ℕ) + 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      lt_self_iff_false, not_lt_of_gt Fin.zero_lt_one] at hij
    dsimp [x]
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hbn : (MetacyclicGroup.genB : G) ^ n' * MetacyclicGroup.genB =
        MetacyclicGroup.genA ^ s := by
      rw [← pow_succ, MetacyclicGroup.genB_pow_n]
    have hb : (MetacyclicGroup.genB : G) =
        (MetacyclicGroup.genB ^ n')⁻¹ * MetacyclicGroup.genA ^ s :=
      eq_inv_mul_of_mul_eq hbn
    have hbinv : (MetacyclicGroup.genB : G)⁻¹ =
        (MetacyclicGroup.genA ^ s)⁻¹ * MetacyclicGroup.genB ^ n' := by
      calc (MetacyclicGroup.genB : G)⁻¹ =
            ((MetacyclicGroup.genB ^ n')⁻¹ * MetacyclicGroup.genA ^ s)⁻¹ := congrArg Inv.inv hb
        _ = (MetacyclicGroup.genA ^ s)⁻¹ * MetacyclicGroup.genB ^ n' := by rw [mul_inv_rev, inv_inv]
    have hrconj_pow : ∀ k : ℕ,
        ((MetacyclicGroup.genB : G) ^ k)⁻¹ * MetacyclicGroup.genA * MetacyclicGroup.genB ^ k =
          MetacyclicGroup.genA ^ (r ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc ((MetacyclicGroup.genB : G) ^ (k + 1))⁻¹ * MetacyclicGroup.genA *
              MetacyclicGroup.genB ^ (k + 1)
          _ = MetacyclicGroup.genB⁻¹ * (((MetacyclicGroup.genB : G) ^ k)⁻¹ *
                MetacyclicGroup.genA * MetacyclicGroup.genB ^ k) * MetacyclicGroup.genB := by
              rw [pow_succ', mul_inv_rev]; group
          _ = MetacyclicGroup.genB⁻¹ * (MetacyclicGroup.genA ^ (r ^ k)) *
                MetacyclicGroup.genB := by rw [ih]
          _ = (MetacyclicGroup.genB⁻¹ * MetacyclicGroup.genA * MetacyclicGroup.genB) ^ (r ^ k) := by
              have hcp := conj_pow (i := r ^ k)
                (a := (MetacyclicGroup.genB : G)⁻¹) (b := (MetacyclicGroup.genA : G))
              rw [inv_inv] at hcp
              exact hcp.symm
          _ = MetacyclicGroup.genA ^ (r ^ (k + 1)) := by
              rw [MetacyclicGroup.conj_genA_genB, ← pow_mul, mul_comm, ← pow_succ]
    have hba : (MetacyclicGroup.genB : G) * MetacyclicGroup.genA * MetacyclicGroup.genB⁻¹ =
        MetacyclicGroup.genA ^ (r ^ n') := by
      calc (MetacyclicGroup.genB : G) * MetacyclicGroup.genA * MetacyclicGroup.genB⁻¹
        _ = ((MetacyclicGroup.genB ^ n')⁻¹ * MetacyclicGroup.genA ^ s) *
              MetacyclicGroup.genA *
              ((MetacyclicGroup.genA ^ s)⁻¹ * MetacyclicGroup.genB ^ n') := by
            rw [hbinv]; congr 2
        _ = ((MetacyclicGroup.genB : G) ^ n')⁻¹ *
              (MetacyclicGroup.genA ^ s * MetacyclicGroup.genA * (MetacyclicGroup.genA ^ s)⁻¹) *
              MetacyclicGroup.genB ^ n' := by group
        _ = ((MetacyclicGroup.genB : G) ^ n')⁻¹ * MetacyclicGroup.genA *
              MetacyclicGroup.genB ^ n' := by
            have hc : Commute ((MetacyclicGroup.genA : G) ^ s) MetacyclicGroup.genA :=
              Commute.pow_self _ _
            rw [hc.eq, mul_assoc, mul_inv_cancel_right, ← mul_assoc]
        _ = MetacyclicGroup.genA ^ (r ^ n') := hrconj_pow n'
    rw [hba]
    exact Subgroup.pow_mem _
      (TauCeti.apply_mem_generatorSuffix x (1 : Fin 2) (by decide : 1 ≤ ((1 : Fin 2) : ℕ)))
      (r ^ n')
  rw [upsilonSubgroup_eq_closure_of_powerConjugate x seq
    (fun i ↦ by fin_cases i <;> dsimp [seq] <;> assumption) hgen hpow hconj]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Fin.exists_fin_two, x, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- For any metacyclic group $G = g(a, b; m, n, r, s)$, the diagonal subgroup $\Delta(G)$ is
generated by $[a, a^\varphi]$, $[b, b^\varphi]$, and $[a, b^\varphi][b, a^\varphi]$. -/
theorem deltaSubgroup_metacyclic_eq_closure (m n r s : ℕ) :
    deltaSubgroup (MetacyclicGroup m n r s) =
      Subgroup.closure
        {nuComm MetacyclicGroup.genA MetacyclicGroup.genA,
         nuComm MetacyclicGroup.genB MetacyclicGroup.genB,
         nuComm MetacyclicGroup.genA MetacyclicGroup.genB *
           nuComm MetacyclicGroup.genB MetacyclicGroup.genA} := by
  let G := MetacyclicGroup m n r s
  let D₀ : Subgroup (NuGroup G) := Subgroup.closure
    {nuComm (MetacyclicGroup.genA : G) MetacyclicGroup.genA,
     nuComm (MetacyclicGroup.genB : G) MetacyclicGroup.genB,
     nuComm (MetacyclicGroup.genA : G) MetacyclicGroup.genB *
       nuComm (MetacyclicGroup.genB : G) MetacyclicGroup.genA}
  have hgenG : Subgroup.closure ({MetacyclicGroup.genA, MetacyclicGroup.genB} : Set G) = ⊤ :=
    metacyclicGroup_closure_genA_genB m n r s
  have hsym : ∀ g h : G, symNuHom g h ∈ D₀ := by
    have hgen_pair : ∀ x ∈ ({MetacyclicGroup.genA, MetacyclicGroup.genB} : Set G),
        ∀ y ∈ ({MetacyclicGroup.genA, MetacyclicGroup.genB} : Set G), symNuHom x y ∈ D₀ := by
      rintro x (rfl | rfl) y (rfl | rfl)
      · rw [symNuHom_apply]
        exact D₀.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
      · rw [symNuHom_apply, nuComm_mul_nuComm_swap_comm]
        exact Subgroup.subset_closure (by simp)
      · rw [symNuHom_apply]
        exact Subgroup.subset_closure (by simp)
      · rw [symNuHom_apply]
        exact D₀.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    have hfix : ∀ x ∈ ({MetacyclicGroup.genA, MetacyclicGroup.genB} : Set G),
        ∀ h : G, symNuHom x h ∈ D₀ := by
      intro x hx h
      let P : Subgroup G :=
        { carrier := {y | symNuHom x y ∈ D₀}
          one_mem' := by simp [D₀.one_mem]
          mul_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
            change symNuHom x (y₁ * y₂) ∈ D₀
            rw [map_mul]
            exact D₀.mul_mem hy₁ hy₂
          inv_mem' := fun {y} hy ↦ by
            change symNuHom x y⁻¹ ∈ D₀
            rw [map_inv]
            exact D₀.inv_mem hy }
      have htop : P = ⊤ := by
        rw [eq_top_iff, ← hgenG, Subgroup.closure_le]
        exact fun y hy ↦ hgen_pair x hx y hy
      exact (htop ▸ Subgroup.mem_top h : h ∈ P)
    have hcomm_sym : ∀ u v : G, symNuHom u v = symNuHom v u := fun u v ↦ by
      rw [symNuHom_apply, symNuHom_apply, nuComm_mul_nuComm_swap_comm]
    intro g h
    let Q : Subgroup G :=
      { carrier := {x | symNuHom x h ∈ D₀}
        one_mem' := by
          change symNuHom 1 h ∈ D₀
          rw [hcomm_sym, map_one]
          exact D₀.one_mem
        mul_mem' := fun {x₁ x₂} hx₁ hx₂ ↦ by
          change symNuHom (x₁ * x₂) h ∈ D₀
          rw [hcomm_sym, map_mul, hcomm_sym h x₁, hcomm_sym h x₂]
          exact D₀.mul_mem hx₁ hx₂
        inv_mem' := fun {x} hx ↦ by
          change symNuHom x⁻¹ h ∈ D₀
          rw [hcomm_sym, map_inv, hcomm_sym h x]
          exact D₀.inv_mem hx }
    have htop : Q = ⊤ := by
      rw [eq_top_iff, ← hgenG, Subgroup.closure_le]
      exact fun x hx ↦ hfix x hx h
    exact (htop ▸ Subgroup.mem_top g : g ∈ Q)
  apply le_antisymm
  · let R : Subgroup G :=
      { carrier := {g | nuComm g g ∈ D₀}
        one_mem' := by simp [D₀.one_mem]
        mul_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
          change nuComm (g₁ * g₂) (g₁ * g₂) ∈ D₀
          have h := nuComm_mul_nuComm_swap g₁ g₂
          have heq : nuComm (g₁ * g₂) (g₁ * g₂) =
              symNuHom g₂ g₁ * nuComm g₁ g₁ * nuComm g₂ g₂ := by
            rw [symNuHom_apply, h]
            group
          rw [heq]
          exact D₀.mul_mem (D₀.mul_mem (hsym g₂ g₁) hg₁) hg₂
        inv_mem' := fun {g} hg ↦ by
          change nuComm g⁻¹ g⁻¹ ∈ D₀
          have h := nuComm_mul_nuComm_swap g g⁻¹
          rw [mul_inv_cancel, nuComm_one_left] at h
          have heq : nuComm g⁻¹ g⁻¹ = (nuComm g g)⁻¹ * (symNuHom g⁻¹ g)⁻¹ := by
            rw [symNuHom_apply, h]
            group
          rw [heq]
          exact D₀.mul_mem (D₀.inv_mem hg) (D₀.inv_mem (hsym g⁻¹ g)) }
    have htop : R = ⊤ := by
      rw [eq_top_iff, ← hgenG, Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    rw [deltaSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    exact (htop ▸ Subgroup.mem_top g : g ∈ R)
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · exact nuComm_self_mem_deltaSubgroup _
    · exact nuComm_self_mem_deltaSubgroup _
    · exact nuComm_mul_nuComm_swap_mem_deltaSubgroup _ _

/-- For any finite metacyclic group $G = g(a, b; m, n, r, s)$ ($0 < m$, $0 < n$),
$\Upsilon(G) = \Delta(G) \sqcup \langle [a, b^\varphi] \rangle$. -/
theorem upsilonSubgroup_metacyclic_eq_delta_sup_zpowers {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n) :
    upsilonSubgroup (MetacyclicGroup m n r s) =
      deltaSubgroup (MetacyclicGroup m n r s) ⊔
        Subgroup.zpowers (nuComm MetacyclicGroup.genA MetacyclicGroup.genB) := by
  let G := MetacyclicGroup m n r s
  apply le_antisymm
  · rw [upsilonSubgroup_metacyclic_eq_closure hm hn, Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact Subgroup.mem_sup_left (nuComm_self_mem_deltaSubgroup _)
    · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    · have hba : nuComm (MetacyclicGroup.genB : G) MetacyclicGroup.genA =
          (nuComm MetacyclicGroup.genA MetacyclicGroup.genB)⁻¹ *
            (nuComm MetacyclicGroup.genA MetacyclicGroup.genB *
              nuComm MetacyclicGroup.genB MetacyclicGroup.genA) := by group
      rw [hba]
      exact Subgroup.mul_mem _
        (Subgroup.mem_sup_right (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)))
        (Subgroup.mem_sup_left (nuComm_mul_nuComm_swap_mem_deltaSubgroup _ _))
    · exact Subgroup.mem_sup_left (nuComm_self_mem_deltaSubgroup _)
  · refine sup_le (deltaSubgroup_le_upsilonSubgroup (G := G)) ?_
    rw [Subgroup.zpowers_le]
    exact nuComm_mem_upsilonSubgroup _ _

end MetacyclicCorollaries

end Papers.arxiv_2510_16178
