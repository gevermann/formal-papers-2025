module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyan Ren, Liming Tang, "Second
   cohomology groups and left-symmetric algebraic structures of the generalized loop
   Heisenberg-Virasoro algebra", arXiv:2511.10970, https://arxiv.org/abs/2511.10970v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_10970/README.md.
-/

public import Papers.arxiv_2511_10970.LeftSymmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Section 3 Source-Errata Counterexamples

This module establishes compiling counterexamples on genuine carriers for the Section 3 statement
and proof-step discrepancies of the preprint, under standard Lean axioms.

## Main declarations

- `printedSystem33_eq5_counterexample`: on $\Gamma = \mathbb{Z}$ (`intAddSubgroup`, $1 \in \Gamma$),
  `paperGradedLSA intAddSubgroup (2/3) 0` satisfies `IsCompatibleLeftSymmetric` yet violates the
  printed fifth equation `PrintedSystem33.eq5_printed`.
- `step_ix_printed_eq11_counterexample`: on $\Gamma = \mathbb{Z}$ (`intAddSubgroup`,
  $1 \in \Gamma$), a graded product `M = gradedMul a b c d e` satisfies full commutator
  compatibility on $\mathcal{L}(\mathbb{Z})$ and Heisenberg associator symmetry
  $(H_{\alpha,i}, H_{\beta,j}, H_{\gamma,k}) = (H_{\beta,j}, H_{\alpha,i}, H_{\gamma,k})$ for all
  weights and modes, yet violates the swapped-sign eleventh equation at $(0, 1, 0, 2, 0, 1)$.
- `printedSystem33_eq11_counterexample`: auxiliary remark for general $\Gamma \le \mathbb{C}$
  outside $1 \in \Gamma$: on $\Gamma = \{0\}$ (`⊥ : AddSubgroup ℂ`), a finite-rank
  $\mathbb{Z}$-graded commutative algebra supported on modes $\{1, 2, 3, 4\}$ satisfies
  `IsCompatibleLeftSymmetric` yet violates `PrintedSystem33.eq11`.
- `virAnsatz34_printed_c_sign_counterexample`: the minus sign printed in the formula for $c$ on
  line 654 fails commutator compatibility $[L_{-1,0}, H_{1,0}] = -H_{0,0}$ on
  $\Gamma = \mathbb{Z}$.
- `virAnsatz34_mode_dependent_m_counterexample`: mode-dependent $m : \mathbb{Z} \to \mathbb{C}$
  produces valid compatible left-symmetric structures on $\mathcal{L}(\mathbb{Z})$ distinct from
  `paperGradedLSA` for every constant $m_0 \in \mathbb{C}$.
- `virAnsatz34_nonzero_de_counterexample`: $(m, \kappa, \lambda) = (0, 1, 1)$ gives a valid
  compatible left-symmetric structure on $\mathcal{L}(\mathbb{Z})$ extending `virAnsatz34 (2/3)`
  with $d \neq 0$ and $e \neq 0$.
- `virAnsatz34_alpha0_counterexample`: the $\alpha_0 = 1$ Kong–Chen–Bai Witt family extends to a
  valid graded compatible left-symmetric structure on $\mathcal{L}(\mathbb{Z})$ distinct from
  `virAnsatz34 ε'` for all $\varepsilon' \in \mathbb{C}$.
- `gaussianInt_admissibleEps_pole_example`: for $\Gamma = \mathbb{Z}[i]$ and $\varepsilon = i$,
  `IsAdmissibleEps i` holds while $1 + \varepsilon\mu = 0$ at $\mu = i \in \Gamma$.

## Source correspondence

- `renqingyan1105.tex` (`arXiv:2511.10970v1`), Section 3:
  - Line 483 (fifth equation of (3.3), in the first lemma of Section 3.1, 14th theorem-like
    environment): `printedSystem33_eq5_counterexample`.
  - Lines 489–490, 615–641 (eleventh equation of (3.3) and proof step `(ix)` of the first lemma of
    Section 3.1, 14th theorem-like environment): `step_ix_printed_eq11_counterexample`,
    `printedSystem33_eq11_counterexample`.
  - Line 654 (second lemma of Section 3.1, 15th theorem-like environment):
    `virAnsatz34_printed_c_sign_counterexample`.
  - Line 741 (second lemma of Section 3.1, 15th theorem-like environment):
    `virAnsatz34_mode_dependent_m_counterexample`.
  - Lines 755–758 (second lemma of Section 3.1, 15th theorem-like environment):
    `virAnsatz34_nonzero_de_counterexample`.
  - Lines 461–473 (Theorem 13, referred to in line 475's heading as Theorem 2):
    `virAnsatz34_alpha0_counterexample`, `gaussianInt_admissibleEps_pole_example`.

## Formalization Notes

All items documented in `README.md#formalization-notes` for Section 3 are formalized as
compiling counterexamples in this module.
-/

@[expose] public section

namespace Papers.arxiv_2511_10970

section GradedCounterexamples

private theorem intAddSubgroup_eps_two_div_three_ne_zero (μ : intAddSubgroup) :
    1 + (2 / 3 : ℂ) * (μ : ℂ) ≠ 0 := by
  rcases mem_intAddSubgroup_iff.mp μ.2 with ⟨n, hn⟩
  rw [← hn]
  exact isAdmissibleEps_two_div_three.one_add_mul_intCast_ne_zero n

/-- On $\Gamma = \mathbb{Z}$ (`intAddSubgroup`) with $\varepsilon = 2/3$ and $b = -\beta$,
$c = d = e = 0$, `gradedMul a b c d e` is a compatible left-symmetric algebra structure on
`GenLoopHeisenbergVirasoro intAddSubgroup`, yet `PrintedSystem33` fails at
$(\alpha, i, \beta, j, \gamma, k) = (1, 0, 2, 0, 1, 0)$ because `eq5_printed` has $a \cdot a$ in
place of $b \cdot b$. -/
theorem printedSystem33_eq5_counterexample :
    let a : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ := virAnsatz34 (2 / 3 : ℂ)
    let b : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ := fun _ _ β _ ↦ -(β : ℂ)
    let c : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ := 0
    let d : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ := 0
    let e : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ := 0
    IsCompatibleLeftSymmetric (gradedMul a b c d e) ∧ ¬ PrintedSystem33 a b c d e := by
  intro a b c d e
  refine ⟨?_, ?_⟩
  · have hb : b = heisLeftCoeff (Γ := intAddSubgroup) (2 / 3 : ℂ) 0 := by
      ext; simp [b, heisLeftCoeff_apply]
    have hc : c = heisRightCoeff (Γ := intAddSubgroup) (2 / 3 : ℂ) 0 := by
      ext; simp [c, heisRightCoeff_apply]
    have hd : d = heisVirCoeff (Γ := intAddSubgroup) (2 / 3 : ℂ) 0 := by
      ext; simp [d, heisVirCoeff_apply]
    have he : e = heisHeisCoeff (Γ := intAddSubgroup) 0 := by
      ext; simp [e, heisHeisCoeff_apply]
    rw [hb, hc, hd, he]
    exact isCompatibleLeftSymmetric_unified intAddSubgroup_eps_two_div_three_ne_zero 0
      (Or.inl fun _ ↦ rfl)
  · intro hprint
    let g1 : intAddSubgroup := intMem one_mem_intAddSubgroup 1
    let g2 : intAddSubgroup := intMem one_mem_intAddSubgroup 2
    have h5 := hprint.eq5_printed g1 0 g2 0 g1 0
    simp only [a, b, virAnsatz34_apply, g1, g2, AddSubgroup.coe_add, coe_intMem] at h5
    norm_num at h5

/-- On $\Gamma = \mathbb{Z}$ (`intAddSubgroup`, satisfying $1 \in \Gamma$ and
$\mathcal{W} \le \mathcal{L}(\mathbb{Z})$), there exist graded coefficient functions `a, b, c, d, e`
such that `M = gradedMul a b c d e` satisfies full commutator compatibility
`∀ x y, M x y - M y x = ⁅x, y⁆` on `GenLoopHeisenbergVirasoro intAddSubgroup` and Heisenberg
associator symmetry `LinearMap.mulAssociator M (heisGen α i) (heisGen β j) (heisGen γ k) =
LinearMap.mulAssociator M (heisGen β j) (heisGen α i) (heisGen γ k)` for all weights and loop
modes, yet violates the swapped-sign equation
`e β j γ k * e α i (β + γ) (j + k) + d α i γ k * c β j (α + γ) (i + k) =
d β j γ k * c α i (β + γ) (j + k) + e α i γ k * e β j (α + γ) (i + k)` at
`(α, i, β, j, γ, k) = (0, 1, 0, 2, 0, 1)`. -/
theorem step_ix_printed_eq11_counterexample :
    let a : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ := fun _ _ β _ ↦ -(β : ℂ)
    let c : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ := fun α i β j ↦
      if α = 0 ∧ β = 0 ∧ i = 2 ∧ j = 2 then 1 else 0
    let b : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ := fun α i β j ↦
      -(β : ℂ) + c β j α i
    let d : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ := fun α i β j ↦
      if α = 0 ∧ β = 0 ∧ i = 1 ∧ j = 1 then 1 else 0
    let e : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ := fun α i β j ↦
      if α = 0 ∧ β = 0 ∧
        ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) then 1 else 0
    let M := gradedMul a b c d e
    (∀ x y : GenLoopHeisenbergVirasoro intAddSubgroup, M x y - M y x = ⁅x, y⁆) ∧
      (∀ (α : intAddSubgroup) (i : ℤ) (β : intAddSubgroup) (j : ℤ)
        (γ : intAddSubgroup) (k : ℤ),
        LinearMap.mulAssociator M (heisGen α i) (heisGen β j) (heisGen γ k) =
          LinearMap.mulAssociator M (heisGen β j) (heisGen α i) (heisGen γ k)) ∧
      e 0 2 0 1 * e 0 1 (0 + 0) (2 + 1) + d 0 1 0 1 * c 0 2 (0 + 0) (1 + 1) ≠
        d 0 2 0 1 * c 0 1 (0 + 0) (2 + 1) + e 0 1 0 1 * e 0 2 (0 + 0) (1 + 1) := by
  intro a c b d e M
  have hd_symm : ∀ α i β j, d β j α i = d α i β j := fun α i β j ↦ by
    by_cases hα : α = 0 <;> by_cases hβ : β = 0 <;>
      simp only [d, hα, hβ, true_and, false_and, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  have he_symm : ∀ α i β j, e β j α i = e α i β j := fun α i β j ↦ by
    by_cases hα : α = 0 <;> by_cases hβ : β = 0 <;>
      simp only [e, hα, hβ, true_and, false_and, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  refine ⟨?_, ?_, ?_⟩
  · have hcomm :
        LinearMap.commBracket M =
          LieAlgebra.lieBracket ℂ (GenLoopHeisenbergVirasoro intAddSubgroup) := by
      refine bilin_ext (fun α i β j ↦ ?_) (fun α i β j ↦ ?_) (fun α i β j ↦ ?_) (fun α i β j ↦ ?_)
      · simp only [LinearMap.commBracket_apply, LieAlgebra.lieBracket_apply, M,
          gradedMul_virGen_virGen, lie_virGen_virGen, add_comm β α, add_comm j i, a]
        module
      · simp only [LinearMap.commBracket_apply, LieAlgebra.lieBracket_apply, M,
          gradedMul_virGen_heisGen, gradedMul_heisGen_virGen, lie_virGen_heisGen, add_comm β α,
          add_comm j i, b]
        module
      · simp only [LinearMap.commBracket_apply, LieAlgebra.lieBracket_apply, M,
          gradedMul_heisGen_virGen, gradedMul_virGen_heisGen, lie_heisGen_virGen, add_comm β α,
          add_comm j i, b]
        module
      · simp only [LinearMap.commBracket_apply, LieAlgebra.lieBracket_apply, M,
          gradedMul_heisGen_heisGen, lie_heisGen_heisGen, add_comm β α, add_comm j i,
          hd_symm α i β j, he_symm α i β j, sub_self]
    exact fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun hcomm x) y
  · intro α i β j γ k
    have hed : ∀ x p y q z r, e y q z r * d x p (y + z) (q + r) = 0 := by
      intro x p y q z r
      by_cases hd0 : d x p (y + z) (q + r) = 0
      · simp [hd0]
      · have hqr : q + r = 1 := by
          simp only [d] at hd0
          split_ifs at hd0 with hp
          · exact hp.2.2.2
          · exact absurd rfl hd0
        have he0 : e y q z r = 0 := by
          simp only [e]
          split_ifs with hp
          · rcases hp.2.2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · rfl
        simp [he0]
    have heq11 :
        d α i γ k * c β j (α + γ) (i + k) + e α i γ k * e β j (α + γ) (i + k) =
          d β j γ k * c α i (β + γ) (j + k) + e β j γ k * e α i (β + γ) (j + k) := by
      by_cases hα : α = 0
      · by_cases hβ : β = 0
        · by_cases hγ : γ = 0
          · subst hα hβ hγ
            simp only [add_zero]
            have hc_sup : ∀ x y : ℤ, c 0 x 0 y ≠ 0 → 1 ≤ x ∧ 1 ≤ y ∧ x + y ≤ 4 := by
              intro x y h; simp only [c, true_and] at h
              split_ifs at h <;> [omega; exact absurd rfl h]
            have hd_sup : ∀ x y : ℤ, d 0 x 0 y ≠ 0 → 1 ≤ x ∧ 1 ≤ y ∧ x + y ≤ 4 := by
              intro x y h; simp only [d, true_and] at h
              split_ifs at h <;> [omega; exact absurd rfl h]
            have he_sup : ∀ x y : ℤ, e 0 x 0 y ≠ 0 → 1 ≤ x ∧ 1 ≤ y ∧ x + y ≤ 4 := by
              intro x y h; simp only [e, true_and] at h
              split_ifs at h <;> [omega; exact absurd rfl h]
            have hkill : ∀ (f g : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ)
                (hf : ∀ x y : ℤ, f 0 x 0 y ≠ 0 → 1 ≤ x ∧ 1 ≤ y ∧ x + y ≤ 4)
                (hg : ∀ x y : ℤ, g 0 x 0 y ≠ 0 → 1 ≤ x ∧ 1 ≤ y ∧ x + y ≤ 4)
                (p q r : ℤ), ¬ (1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ r ∧ p + q + r ≤ 4) →
                f 0 q 0 r * g 0 p 0 (q + r) = 0 := by
              intro f g hf hg p q r hnot
              by_cases h1 : f 0 q 0 r = 0
              · simp [h1]
              · by_cases h2 : g 0 p 0 (q + r) = 0
                · simp [h2]
                · obtain ⟨hq, hr, _⟩ := hf q r h1
                  obtain ⟨hp, _, _⟩ := hg p (q + r) h2
                  exact absurd ⟨hp, hq, hr, by omega⟩ hnot
            by_cases hdom : 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ i + j + k ≤ 4
            · have hi : i = 1 ∨ i = 2 := by omega
              have hj : j = 1 ∨ j = 2 := by omega
              have hk : k = 1 ∨ k = 2 := by omega
              rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
                rcases hk with rfl | rfl <;> simp [c, d, e]
            · have hdc1 := hkill d c hd_sup hc_sup j i k
                (fun h ↦ hdom ⟨h.2.1, h.1, h.2.2.1, by omega⟩)
              have hdc2 := hkill d c hd_sup hc_sup i j k hdom
              have hee1 := hkill e e he_sup he_sup j i k
                (fun h ↦ hdom ⟨h.2.1, h.1, h.2.2.1, by omega⟩)
              have hee2 := hkill e e he_sup he_sup i j k hdom
              simp [hdc1, hdc2, hee1, hee2]
          · simp [d, e, hγ]
        · simp [c, d, e, hβ]
      · simp [c, d, e, hα]
    have hΓ1 : (α + β) + γ = α + (β + γ) := add_assoc α β γ
    have hΓ2 : β + (α + γ) = α + (β + γ) := by abel
    have hZ1 : (i + j) + k = i + (j + k) := add_assoc i j k
    have hZ2 : j + (i + k) = i + (j + k) := by omega
    rw [← sub_eq_zero]
    simp only [LinearMap.mulAssociator_apply, M, gradedMul_heisGen_heisGen,
      gradedMul_virGen_heisGen, gradedMul_heisGen_virGen, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, add_comm β α, add_comm j i, hd_symm α i β j, he_symm α i β j, hΓ1, hΓ2,
      hZ1, hZ2]
    have hgoal :
        (d α i β j • b (α + β) (i + j) γ k • heisGen (α + (β + γ)) (i + (j + k)) +
          e α i β j • (d (α + β) (i + j) γ k • virGen (α + (β + γ)) (i + (j + k)) +
            e (α + β) (i + j) γ k • heisGen (α + (β + γ)) (i + (j + k))) -
          (d β j γ k • c α i (β + γ) (j + k) • heisGen (α + (β + γ)) (i + (j + k)) +
            e β j γ k • (d α i (β + γ) (j + k) • virGen (α + (β + γ)) (i + (j + k)) +
              e α i (β + γ) (j + k) • heisGen (α + (β + γ)) (i + (j + k))))) -
        (d α i β j • b (α + β) (i + j) γ k • heisGen (α + (β + γ)) (i + (j + k)) +
          e α i β j • (d (α + β) (i + j) γ k • virGen (α + (β + γ)) (i + (j + k)) +
            e (α + β) (i + j) γ k • heisGen (α + (β + γ)) (i + (j + k))) -
          (d α i γ k • c β j (α + γ) (i + k) • heisGen (α + (β + γ)) (i + (j + k)) +
            e α i γ k • (d β j (α + γ) (i + k) • virGen (α + (β + γ)) (i + (j + k)) +
              e β j (α + γ) (i + k) • heisGen (α + (β + γ)) (i + (j + k))))) =
        (e α i γ k * d β j (α + γ) (i + k) - e β j γ k * d α i (β + γ) (j + k)) •
          virGen (α + (β + γ)) (i + (j + k)) +
        ((d α i γ k * c β j (α + γ) (i + k) + e α i γ k * e β j (α + γ) (i + k)) -
          (d β j γ k * c α i (β + γ) (j + k) + e β j γ k * e α i (β + γ) (j + k))) •
          heisGen (α + (β + γ)) (i + (j + k)) := by
      module
    rw [hgoal, hed β j α i γ k, hed α i β j γ k, heq11, sub_self, zero_smul, zero_add, sub_self,
      zero_smul]
  · simp only [add_zero, e, d, c]
    norm_num

/-- Auxiliary general-$\Gamma$ counterexample outside $1 \in \Gamma$: on $\Gamma = \{0\}$
(`⊥ : AddSubgroup ℂ`), the $6$-dimensional $\mathbb{Z}$-graded commutative associative algebra with
$H_1^2 = 2L_2 - H_2$, $L_2 H_1 = H_3$, $H_1 H_2 = L_3$, $L_2 H_2 = H_2^2 = H_4$, $L_3 H_1 = H_4$,
and $H_1 H_3 = -H_4$ satisfies `IsCompatibleLeftSymmetric` yet violates `PrintedSystem33.eq11` at
$(\alpha, i, \beta, j, \gamma, k) = (0, 1, 0, 2, 0, 1)$. -/
theorem printedSystem33_eq11_counterexample :
    let a : (⊥ : AddSubgroup ℂ) → ℤ → (⊥ : AddSubgroup ℂ) → ℤ → ℂ := 0
    let b : (⊥ : AddSubgroup ℂ) → ℤ → (⊥ : AddSubgroup ℂ) → ℤ → ℂ := fun _ i _ j ↦
      if (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 1) then 1 else 0
    let c : (⊥ : AddSubgroup ℂ) → ℤ → (⊥ : AddSubgroup ℂ) → ℤ → ℂ := fun α i β j ↦ b β j α i
    let d : (⊥ : AddSubgroup ℂ) → ℤ → (⊥ : AddSubgroup ℂ) → ℤ → ℂ := fun _ i _ j ↦
      if i = 1 ∧ j = 1 then 2 else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
    let e : (⊥ : AddSubgroup ℂ) → ℤ → (⊥ : AddSubgroup ℂ) → ℤ → ℂ := fun _ i _ j ↦
      if i = 1 ∧ j = 1 then -1
      else if i = 2 ∧ j = 2 then 1
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -1 else 0
    IsCompatibleLeftSymmetric (gradedMul a b c d e) ∧ ¬ PrintedSystem33 a b c d e := by
  intro a b c d e
  have hb_sup : ∀ i j : ℤ, b 0 i 0 j ≠ 0 → 1 ≤ i ∧ 1 ≤ j ∧ i + j ≤ 4 := by
    intro i j h; simp only [b] at h; split_ifs at h with hp <;> [omega; exact absurd rfl h]
  have hd_sup : ∀ i j : ℤ, d 0 i 0 j ≠ 0 → 1 ≤ i ∧ 1 ≤ j ∧ i + j ≤ 4 := by
    intro i j h; simp only [d] at h; split_ifs at h <;> first | omega | exact absurd rfl h
  have he_sup : ∀ i j : ℤ, e 0 i 0 j ≠ 0 → 1 ≤ i ∧ 1 ≤ j ∧ i + j ≤ 4 := by
    intro i j h; simp only [e] at h; split_ifs at h <;> first | omega | exact absurd rfl h
  have hc_sup : ∀ i j : ℤ, c 0 i 0 j ≠ 0 → 1 ≤ i ∧ 1 ≤ j ∧ i + j ≤ 4 := by
    intro i j h; obtain ⟨hi, hj, hij⟩ := hb_sup j i h; exact ⟨hj, hi, by omega⟩
  have hkill : ∀ (f g : (⊥ : AddSubgroup ℂ) → ℤ → (⊥ : AddSubgroup ℂ) → ℤ → ℂ)
      (hf : ∀ x y : ℤ, f 0 x 0 y ≠ 0 → 1 ≤ x ∧ 1 ≤ y ∧ x + y ≤ 4)
      (hg : ∀ x y : ℤ, g 0 x 0 y ≠ 0 → 1 ≤ x ∧ 1 ≤ y ∧ x + y ≤ 4)
      (i j k : ℤ), ¬ (1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ i + j + k ≤ 4) →
      f 0 j 0 k * g 0 i 0 (j + k) = 0 := by
    intro f g hf hg i j k hnot
    by_cases h1 : f 0 j 0 k = 0
    · simp [h1]
    · by_cases h2 : g 0 i 0 (j + k) = 0
      · simp [h2]
      · obtain ⟨hj, hk, _⟩ := hf j k h1
        obtain ⟨hi, _, hsum⟩ := hg i (j + k) h2
        exact absurd ⟨hi, hj, hk, by omega⟩ hnot
  have hquad : ∀ i j k : ℤ,
      ((e 0 j 0 k * b 0 i 0 (j + k) = b 0 i 0 k * e 0 j 0 (i + k)) ∧
       (d 0 i 0 k * c 0 j 0 (i + k) + e 0 i 0 k * e 0 j 0 (i + k) =
        d 0 j 0 k * c 0 i 0 (j + k) + e 0 j 0 k * e 0 i 0 (j + k))) ∧
      (b 0 j 0 k * b 0 i 0 (j + k) = 0 ∧
       c 0 j 0 k * b 0 i 0 (j + k) = 0 ∧
       b 0 i 0 k * d 0 j 0 (i + k) = 0 ∧
       c 0 j 0 k * d 0 i 0 (j + k) = c 0 i 0 k * d 0 j 0 (i + k) ∧
       c 0 j 0 k * e 0 i 0 (j + k) = c 0 i 0 k * e 0 j 0 (i + k) ∧
       e 0 j 0 k * d 0 i 0 (j + k) = e 0 i 0 k * d 0 j 0 (i + k)) := by
    intro i j k
    by_cases hdom : 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ i + j + k ≤ 4
    · have hi : i = 1 ∨ i = 2 := by omega
      have hj : j = 1 ∨ j = 2 := by omega
      have hk : k = 1 ∨ k = 2 := by omega
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
        simp [b, c, d, e] <;> norm_num
    · have hb1 := hkill b b hb_sup hb_sup i j k hdom
      have hb2 := hkill c b hc_sup hb_sup i j k hdom
      have hb3 : b 0 i 0 k * d 0 j 0 (i + k) = 0 :=
        hkill b d hb_sup hd_sup j i k (fun h ↦ hdom ⟨h.2.1, h.1, h.2.2.1, by omega⟩)
      have hc1 := hkill c d hc_sup hd_sup i j k hdom
      have hc1' := hkill c d hc_sup hd_sup j i k (fun h ↦ hdom ⟨h.2.1, h.1, h.2.2.1, by omega⟩)
      have hc2 := hkill c e hc_sup he_sup i j k hdom
      have hc2' := hkill c e hc_sup he_sup j i k (fun h ↦ hdom ⟨h.2.1, h.1, h.2.2.1, by omega⟩)
      have he1 := hkill e d he_sup hd_sup i j k hdom
      have he1' := hkill e d he_sup hd_sup j i k (fun h ↦ hdom ⟨h.2.1, h.1, h.2.2.1, by omega⟩)
      have heb1 := hkill e b he_sup hb_sup i j k hdom
      have hbe1 : b 0 i 0 k * e 0 j 0 (i + k) = 0 :=
        hkill b e hb_sup he_sup j i k (fun h ↦ hdom ⟨h.2.1, h.1, h.2.2.1, by omega⟩)
      have hdc1 : d 0 i 0 k * c 0 j 0 (i + k) = 0 :=
        hkill d c hd_sup hc_sup j i k (fun h ↦ hdom ⟨h.2.1, h.1, h.2.2.1, by omega⟩)
      have hdc2 : d 0 j 0 k * c 0 i 0 (j + k) = 0 := hkill d c hd_sup hc_sup i j k hdom
      have hee1 : e 0 i 0 k * e 0 j 0 (i + k) = 0 :=
        hkill e e he_sup he_sup j i k (fun h ↦ hdom ⟨h.2.1, h.1, h.2.2.1, by omega⟩)
      have hee2 := hkill e e he_sup he_sup i j k hdom
      simp only [heb1, hbe1, hdc1, hdc2, hee1, hee2, hb1, hb2, hb3, hc1, hc1', hc2, hc2', he1,
        he1', add_zero, and_self]
  refine ⟨(isCompatibleLeftSymmetric_gradedMul_iff a b c d e).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro α i β j
    obtain rfl : α = 0 := Subsingleton.elim α 0
    obtain rfl : β = 0 := Subsingleton.elim β 0
    simp [a]
  · intro α i β j
    obtain rfl : α = 0 := Subsingleton.elim α 0
    obtain rfl : β = 0 := Subsingleton.elim β 0
    simp [c]
  · intro α i β j; simp only [d]; split_ifs <;> first | omega | rfl
  · intro α i β j; simp only [e]; split_ifs <;> first | omega | rfl
  · intro α i β j γ k; simp [a]
  · intro α i β j γ k
    obtain rfl : α = 0 := Subsingleton.elim α 0
    obtain rfl : β = 0 := Subsingleton.elim β 0
    obtain rfl : γ = 0 := Subsingleton.elim γ 0
    simp only [add_zero, ZeroMemClass.coe_zero, sub_self, zero_mul, (hquad i j k).2.1,
      (hquad j i k).2.1, sub_self]
  · intro α i β j γ k
    obtain rfl : α = 0 := Subsingleton.elim α 0
    obtain rfl : β = 0 := Subsingleton.elim β 0
    obtain rfl : γ = 0 := Subsingleton.elim γ 0
    simp only [add_zero, ZeroMemClass.coe_zero, neg_zero, zero_mul, a, Pi.zero_apply,
      (hquad i j k).2.2.1, sub_zero]
  · intro α i β j γ k
    obtain rfl : α = 0 := Subsingleton.elim α 0
    obtain rfl : β = 0 := Subsingleton.elim β 0
    obtain rfl : γ = 0 := Subsingleton.elim γ 0
    simp only [add_zero, ZeroMemClass.coe_zero, neg_zero, zero_mul, a, Pi.zero_apply, mul_zero,
      zero_sub, (hquad i j k).2.2.2.1, neg_zero]
  · intro α i β j γ k
    obtain rfl : α = 0 := Subsingleton.elim α 0
    obtain rfl : β = 0 := Subsingleton.elim β 0
    obtain rfl : γ = 0 := Subsingleton.elim γ 0
    simp only [add_zero, ZeroMemClass.coe_zero, neg_zero, zero_mul, sub_eq_zero, (hquad i j k).1.1]
  · intro α i β j γ k
    obtain rfl : α = 0 := Subsingleton.elim α 0
    obtain rfl : β = 0 := Subsingleton.elim β 0
    obtain rfl : γ = 0 := Subsingleton.elim γ 0
    simp only [add_zero]
    exact sub_eq_zero.mpr (hquad i j k).2.2.2.2.1
  · intro α i β j γ k
    obtain rfl : α = 0 := Subsingleton.elim α 0
    obtain rfl : β = 0 := Subsingleton.elim β 0
    obtain rfl : γ = 0 := Subsingleton.elim γ 0
    simp only [add_zero]
    exact sub_eq_zero.mpr (hquad i j k).2.2.2.2.2.1
  · intro α i β j γ k
    obtain rfl : α = 0 := Subsingleton.elim α 0
    obtain rfl : β = 0 := Subsingleton.elim β 0
    obtain rfl : γ = 0 := Subsingleton.elim γ 0
    simp only [add_zero, (hquad i j k).1.2]
  · intro α i β j γ k
    obtain rfl : α = 0 := Subsingleton.elim α 0
    obtain rfl : β = 0 := Subsingleton.elim β 0
    obtain rfl : γ = 0 := Subsingleton.elim γ 0
    simp only [add_zero]
    exact sub_eq_zero.mpr (hquad i j k).2.2.2.2.2.2
  · intro hprint
    have h11 := hprint.eq11 0 1 0 2 0 1
    simp only [add_zero, e, d, c, b] at h11
    norm_num at h11

/-- On $\Gamma = \mathbb{Z}$ (`intAddSubgroup`) with $\varepsilon = 2/3$ and $m_0 = 1$, replacing
`heisRightCoeff` by $c(\alpha, i, \beta, j) = -\beta (1 + \varepsilon\beta) \delta_{\alpha+\beta,0}$
fails commutator compatibility $[L_{-1,0}, H_{1,0}] = -H_{0,0}$. -/
theorem virAnsatz34_printed_c_sign_counterexample :
    let ε : ℂ := 2 / 3
    let a : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ := virAnsatz34 ε
    let b : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ := heisLeftCoeff ε (fun _ ↦ 1)
    let c_printed : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ :=
      fun α _ β _ ↦ -(β : ℂ) * (1 + ε * (β : ℂ)) * (if α + β = 0 then 1 else 0)
    ¬ IsCompatibleLeftSymmetric (gradedMul a b c_printed 0 0) := by
  intro ε a b c_printed hcomp
  have hsys := (isCompatibleLeftSymmetric_gradedMul_iff a b c_printed 0 0).mp hcomp
  let gm1 : intAddSubgroup := intMem one_mem_intAddSubgroup (-1)
  let g1 : intAddSubgroup := intMem one_mem_intAddSubgroup 1
  have h2 := hsys.eq2 gm1 0 g1 0
  have hgm1_g1 : gm1 + g1 = 0 := by ext; simp [gm1, g1]
  have hg1_gm1 : g1 + gm1 = 0 := by ext; simp [gm1, g1]
  simp only [b, c_printed, heisLeftCoeff_apply, ε, hgm1_g1, hg1_gm1, gm1, g1, coe_intMem] at h2
  norm_num at h2

/-- On $\Gamma = \mathbb{Z}$ (`intAddSubgroup`) and $\varepsilon = 2/3$, the mode-dependent choice
$m(s) = 0$ ($s = 0$) and $m(s) = 1$ ($s \neq 0$) gives a compatible left-symmetric structure
extending `virAnsatz34 (2/3)` that is not equal to `paperGradedLSA intAddSubgroup (2/3) m₀` for any
constant $m_0 \in \mathbb{C}$. -/
theorem virAnsatz34_mode_dependent_m_counterexample :
    let ε : ℂ := 2 / 3
    let m : ℤ → ℂ := fun s ↦ if s = 0 then 0 else 1
    let mul := gradedMul (virAnsatz34 (Γ := intAddSubgroup) ε) (heisLeftCoeff ε m)
      (heisRightCoeff ε m) 0 0
    IsCompatibleLeftSymmetric mul ∧ ∀ m₀ : ℂ, mul ≠ paperGradedLSA intAddSubgroup ε m₀ := by
  intro ε m mul
  refine ⟨?_, ?_⟩
  · have hmul : mul = gradedMul (virAnsatz34 (Γ := intAddSubgroup) ε) (heisLeftCoeff ε m)
        (heisRightCoeff ε m) (heisVirCoeff ε 0) (heisHeisCoeff 0) := by
      refine gradedMul_eq_iff.mpr ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> ext <;> simp
    rw [hmul]
    exact isCompatibleLeftSymmetric_unified intAddSubgroup_eps_two_div_three_ne_zero m
      (Or.inr ⟨rfl, rfl⟩)
  · intro m₀ hEq
    rw [paperGradedLSA_def, gradedMul_eq_iff] at hEq
    rcases hEq with ⟨_, _, hc, _, _⟩
    let gm1 : intAddSubgroup := intMem one_mem_intAddSubgroup (-1)
    let g1 : intAddSubgroup := intMem one_mem_intAddSubgroup 1
    have h0 := congr_arg (fun f ↦ f gm1 0 g1 0) hc
    have h1 := congr_arg (fun f ↦ f gm1 1 g1 0) hc
    have hsum : gm1 + g1 = 0 := by ext; simp [gm1, g1]
    simp only [heisRightCoeff_apply, hsum, m, ε, gm1, g1, coe_intMem] at h0 h1
    norm_num at h0 h1
    exact zero_ne_one (h0.symm.trans h1)

/-- On $\Gamma = \mathbb{Z}$ (`intAddSubgroup`) and $\varepsilon = 2/3$, setting $m = 0$ and
$(\kappa, \lambda) = (1, 1)$ produces a compatible left-symmetric structure extending
`virAnsatz34 (2/3)` with non-vanishing $d$ and $e$. -/
theorem virAnsatz34_nonzero_de_counterexample :
    let ε : ℂ := 2 / 3
    let d := heisVirCoeff (Γ := intAddSubgroup) ε 1
    let e := heisHeisCoeff (Γ := intAddSubgroup) 1
    IsCompatibleLeftSymmetric
        (gradedMul (virAnsatz34 ε) (heisLeftCoeff ε 0) (heisRightCoeff ε 0) d e) ∧
      d ≠ 0 ∧ e ≠ 0 := by
  intro ε d e
  refine ⟨isCompatibleLeftSymmetric_unified intAddSubgroup_eps_two_div_three_ne_zero 0
      (Or.inl fun _ ↦ rfl), ?_, ?_⟩
  · intro hd0
    have h0 := congr_arg (fun f ↦ f 0 0 0 0) hd0
    simp [d, heisVirCoeff_apply] at h0
  · intro he0
    have h0 := congr_arg (fun f ↦ f 0 0 0 0) he0
    simp [e, heisHeisCoeff_apply] at h0

/-- On $\Gamma = \mathbb{Z}$ (`intAddSubgroup`) and $\varepsilon = 2/3$, the $\alpha_0 = 1$
Kong–Chen–Bai Witt multiplication extended by $b = -\beta$ and $c = d = e = 0$ is a graded
compatible left-symmetric structure whose $(L_{0,0}, L_{0,0})$ coefficient equals $1 \neq 0$, so it
is distinct from `virAnsatz34 ε'` for every $\varepsilon' \in \mathbb{C}$. -/
theorem virAnsatz34_alpha0_counterexample :
    let ε : ℂ := 2 / 3
    let a : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ := fun α _ β _ ↦
      (1 + ε * (β : ℂ)) * (1 - (β : ℂ) + ε * (α : ℂ)) / (1 + ε * ((α : ℂ) + (β : ℂ)))
    let b : intAddSubgroup → ℤ → intAddSubgroup → ℤ → ℂ := fun _ _ β _ ↦ -(β : ℂ)
    IsCompatibleLeftSymmetric (gradedMul a b 0 0 0) ∧
      ∀ ε' : ℂ, a ≠ virAnsatz34 ε' := by
  intro ε a b
  refine ⟨(isCompatibleLeftSymmetric_gradedMul_iff a b 0 0 0).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro α i β j
    have hden : 1 + ε * ((α : ℂ) + (β : ℂ)) ≠ 0 := by
      simpa [AddSubgroup.coe_add] using intAddSubgroup_eps_two_div_three_ne_zero (α + β)
    simp only [a]
    have hcomm : (β : ℂ) + (α : ℂ) = (α : ℂ) + (β : ℂ) := add_comm _ _
    rw [hcomm]
    field_simp [hden]
    ring
  · intro α i β j
    simp [b]
  · intro _ _ _ _; rfl
  · intro _ _ _ _; rfl
  · intro α i β j γ k
    have hbg : 1 + ε * ((β : ℂ) + (γ : ℂ)) ≠ 0 := by
      simpa [AddSubgroup.coe_add] using intAddSubgroup_eps_two_div_three_ne_zero (β + γ)
    have hag : 1 + ε * ((α : ℂ) + (γ : ℂ)) ≠ 0 := by
      simpa [AddSubgroup.coe_add] using intAddSubgroup_eps_two_div_three_ne_zero (α + γ)
    have habg : 1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ)) ≠ 0 := by
      simpa [AddSubgroup.coe_add, add_assoc] using
        intAddSubgroup_eps_two_div_three_ne_zero (α + (β + γ))
    have habg' : 1 + ε * ((α : ℂ) + ((β : ℂ) + (γ : ℂ))) ≠ 0 := by
      simpa [add_assoc] using habg
    have hbag : 1 + ε * ((β : ℂ) + ((α : ℂ) + (γ : ℂ))) ≠ 0 := by
      rw [← add_assoc, add_comm (β : ℂ) (α : ℂ)]; exact habg
    simp only [a, AddSubgroup.coe_add]
    field_simp [hbg, hag, habg, habg', hbag]
    ring
  · intro α i β j γ k
    simp only [b, AddSubgroup.coe_add]
    ring
  · intro _ _ _ _ _ _; simp
  · intro _ _ _ _ _ _; simp
  · intro _ _ _ _ _ _; simp
  · intro _ _ _ _ _ _; simp
  · intro _ _ _ _ _ _; simp
  · intro _ _ _ _ _ _; simp
  · intro _ _ _ _ _ _; simp
  · intro ε' hEq
    have h0 := congr_arg (fun f ↦ f 0 0 0 0) hEq
    simp [a, virAnsatz34_apply] at h0

/-- For $\Gamma = \mathbb{Z}[i]$ (`gaussianIntAddSubgroup`) and $\varepsilon = i$,
`IsAdmissibleEps ε` holds while $1 + \varepsilon \mu = 0$ at $\mu = i \in \Gamma$, showing why
$\forall \mu \in \Gamma,\, 1 + \varepsilon\mu \neq 0$ is needed beyond $\Gamma = \mathbb{Z}$. -/
theorem gaussianInt_admissibleEps_pole_example :
    IsAdmissibleEps Complex.I ∧
      1 + Complex.I * ((⟨Complex.I, I_mem_gaussianIntAddSubgroup⟩ : gaussianIntAddSubgroup) : ℂ) =
        0 := by
  refine ⟨isAdmissibleEps_I, ?_⟩
  simp [Complex.I_mul_I]

end GradedCounterexamples

end Papers.arxiv_2511_10970
