module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Basso, Shirshendu Ganguly, Alistair
   Sinclair, Nikhil Srivastava, Zachary Stier, Thuy-Duong Vuong, "On quantum to classical
   comparison for Davies generators", arXiv:2510.07267 (v1), https://arxiv.org/abs/2510.07267.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07267.GenericAPBase
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Absence of Long Arithmetic Progressions in Perturbed Hamiltonians

Formalizes the generic absence of $3$-term arithmetic progressions and repeated eigenvalues under
local perturbations (`intro.tex:234-236` and `absence_of_long_arithmetic_progression.tex:31-44,
79-140`), together with the sharp repaired hypothesis and counterexamples for `thm:generic higher
order term`.

## Main declarations

- `Papers.arxiv_2510_07267.prop_generic_transverse_field_helper`,
  `Papers.arxiv_2510_07267.thm_generic_transverse_field`: generic absence of $3$-APs and
  repeated eigenvalues under local external-field perturbations.
- `Papers.arxiv_2510_07267.prop_generic_quadratic_helper`,
  `Papers.arxiv_2510_07267.thm_generic_quadratic_term`,
  `Papers.arxiv_2510_07267.cor_ising_connected_graph`,
  `Papers.arxiv_2510_07267.cor_ising_transverse_field`: generic absence of $3$-APs for
  connected-graph quadratic perturbations and transverse-field Ising Hamiltonians.
- `Papers.arxiv_2510_07267.claim_higher_order_prod_eq`,
  `Papers.arxiv_2510_07267.prop_generic_higher_order_helper`,
  `Papers.arxiv_2510_07267.thm_generic_higher_order_term`: sharp repaired higher-order
  perturbation theorem under `n < 2 ∨ (1 ≤ k ∧ k < n) ∨ (n = 2 ∧ k = 2)`.
- `Papers.arxiv_2510_07267.higherOrderCounterexampleProp`,
  `Papers.arxiv_2510_07267.genericHigherOrder_counterexample_k_zero`,
  `Papers.arxiv_2510_07267.genericHigherOrder_counterexample_k_gt_n`,
  `Papers.arxiv_2510_07267.genericHigherOrder_counterexample_k_eq_n`: counterexamples showing
  sharpness for `k = 0`, `k > n`, and `k = n ≥ 3`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix MatrixGroups

namespace Papers.arxiv_2510_07267

open QuantumInformation

section GenericAPTheorems

private def bitSpinZ (b : Bool) : ℤ := if b then -1 else 1

@[simp]
private lemma coe_bitSpinZ (b : Bool) : (bitSpinZ b : ℝ) = bitSpin b := by
  cases b <;> simp [bitSpinZ]

private lemma bitSpinZ_mem (b : Bool) : bitSpinZ b = 1 ∨ bitSpinZ b = -1 := by
  cases b <;> simp [bitSpinZ]

private lemma bitSpinZ_injective : Function.Injective bitSpinZ := fun a b hab ↦ by
  cases a <;> cases b <;> simp_all [bitSpinZ]

private lemma bitSpin_ne_zero (b : Bool) : bitSpin b ≠ 0 := by
  cases b <;> simp

private lemma prod_bitSpinZ_mem {α : Type*} (S : Finset α) (z : α → Bool) :
    (∏ i ∈ S, bitSpinZ (z i)) = 1 ∨ (∏ i ∈ S, bitSpinZ (z i)) = -1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi]
    rcases bitSpinZ_mem (z i) with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]

private lemma prod_bitSpinZ_triple {a b c : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (h : a + b - 2 * c = 0) : a = b ∧ b = c := by omega

private lemma sum_triple_zsmul_eq {n : ℕ} {κ : Type*} [Fintype κ] (A : κ → ℝ)
    (f : (Fin n → Bool) → κ → ℤ) (v w z : Fin n → Bool) :
    (∑ e : κ, (f v e + f w e - 2 * f z e : ℤ) • A e) =
      (∑ e : κ, A e * (f v e : ℝ)) + (∑ e : κ, A e * (f w e : ℝ)) -
        2 * (∑ e : κ, A e * (f z e : ℝ)) := by
  simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  refine congr_arg₂ (· - ·) (congr_arg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma pauliSiteX_isHermitian {n : ℕ} (i : Fin n) :
    (pauliSiteX i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).IsHermitian := by
  rw [← qubitSiteOp_pauliX_eq_pauliSiteX]
  exact qubitSiteOp_isHermitian (pauliBitMat_isHermitian true false) i

/-- Helper proposition (`prop:generic transverse field helper`,
`absence_of_long_arithmetic_progression.tex:79-81`): if `h₁, ..., hₙ` are $\mathbb{Z}$-linearly
independent and `P` is a non-scalar $2 \times 2$ Hermitian matrix, then $\sum_i h_i P_i$ has
neither multiset $3$-APs nor repeated eigenvalues. -/
lemma prop_generic_transverse_field_helper {n : ℕ} {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P.IsHermitian) (hP_ns : ∀ c : ℂ, P ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    {h : Fin n → ℝ} (hh : LinearIndependent ℤ h) :
    ¬ HasMultisetAP (specMultiset (qubitFieldSum n P h)) 3 ∧
      HasSimpleSpectrum (qubitFieldSum n P h) := by
  let c₁ := hP.eigenvalues 0; let c₂ := hP.eigenvalues 1
  have hc_ne : c₁ ≠ c₂ := fun heq ↦ by
    apply hP_ns (c₁ : ℂ)
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hP.eigenvalues) =
        (c₁ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [c₁, c₂, heq]
    rw [hP.spectral_theorem, hdiag]
    simp [Unitary.conjStarAlgAut_apply]
  have hc_half : (c₁ - c₂) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hc_ne) (by norm_num)
  have hspec := specMultiset_qubitFieldSum hP h
  let eig : (Fin n → Bool) → ℝ := fun z ↦
    (c₁ - c₂) / 2 * (∑ i : Fin n, bitSpin (z i) * h i) + (c₁ + c₂) / 2 * (∑ i : Fin n, h i)
  refine ⟨fun hap ↦ ?_, ?_⟩
  · rw [hspec] at hap; obtain ⟨v, w, z, hvw, _, _, heq0⟩ := exists_triple_of_hasMultisetAP_map hap
    have hsum0 : (∑ i : Fin n, (bitSpinZ (v i) + bitSpinZ (w i) - 2 * bitSpinZ (z i) : ℤ) • h i) =
        0 := by
      refine (mul_eq_zero.mp ?_).resolve_left hc_half
      calc _ = (c₁ - c₂) / 2 * ((∑ i : Fin n, bitSpin (v i) * h i) +
              (∑ i : Fin n, bitSpin (w i) * h i) - 2 * (∑ i : Fin n, bitSpin (z i) * h i)) := by
            simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
              coe_bitSpinZ, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              Finset.mul_sum]
            exact congrArg ((c₁ - c₂) / 2 * ·)
              (congr_arg₂ (· - ·) rfl (Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _))
        _ = eig v + eig w - 2 * eig z := by dsimp only [eig]; ring
        _ = 0 := heq0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hvw
    have hci := Fintype.linearIndependent_iff.mp hh _ hsum0 i
    cases hv : v i <;> cases hw : w i <;> cases hz : z i <;> simp [bitSpinZ, hv, hw, hz] at hi hci
  · rw [hasSimpleSpectrum_iff, hspec, Multiset.nodup_map_iff_of_injective]
    · exact Finset.univ.nodup
    · intro v w heig; by_contra hvw
      have hsum0 : (∑ i : Fin n, (bitSpinZ (v i) - bitSpinZ (w i) : ℤ) • h i) = 0 := by
        refine (mul_eq_zero.mp ?_).resolve_left hc_half
        calc _ = (c₁ - c₂) / 2 * ((∑ i : Fin n, bitSpin (v i) * h i) -
                (∑ i : Fin n, bitSpin (w i) * h i)) := by
              simp only [zsmul_eq_mul, Int.cast_sub, coe_bitSpinZ, sub_mul,
                Finset.sum_sub_distrib]
          _ = eig v - eig w := by dsimp only [eig]; ring
          _ = 0 := sub_eq_zero.mpr heig
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hvw
      have hci := Fintype.linearIndependent_iff.mp hh _ hsum0 i
      cases hv : v i <;> cases hw : w i <;> simp [bitSpinZ, hv, hw] at hi hci

/-- **Theorem (`thm:generic transverse field`, `intro.tex:234-236`)**: for any fixed Hermitian
$H_0$ and non-scalar $2 \times 2$ Hermitian $P$, the set of external fields $h \in \mathbb{R}^n$
for which $H_0 + \sum_{i=0}^{n-1} h_i P_i$ has a $3$-AP or repeated eigenvalues has Lebesgue
measure $0$. -/
theorem thm_generic_transverse_field {n : ℕ}
    {H₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH₀ : H₀.IsHermitian)
    {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.IsHermitian)
    (hP_ns : ∀ c : ℂ, P ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    (volume : Measure (Fin n → ℝ))
      {h : Fin n → ℝ | HasMultisetAP (specMultiset (H₀ + qubitFieldSum n P h)) 3 ∨
        ¬ HasSimpleSpectrum (H₀ + qubitFieldSum n P h)} = 0 := by
  obtain ⟨h₀, hh₀⟩ := exists_zLinearIndependent_real n
  obtain ⟨hap, hsim⟩ := prop_generic_transverse_field_helper hP hP_ns hh₀
  rw [qubitFieldSum_def] at hap hsim
  simp_rw [qubitFieldSum_def]
  exact measure_zero_hasMultisetAP_or_not_simple_of_affine hH₀ (qubitSiteOp_isHermitian hP) hap hsim

/-- Helper proposition (`absence_of_long_arithmetic_progression.tex:99-101`): if `G` is connected
and edge couplings `A : G.edgeSet → ℝ` are $\mathbb{Z}$-linearly independent, then
$\sum_{e \in E(G)} A_e X_u X_v$ has no multiset $3$-AP. -/
lemma prop_generic_quadratic_helper {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (hG : G.Connected) {A : G.edgeSet → ℝ} (hA : LinearIndependent ℤ A) :
    ¬ HasMultisetAP
      (specMultiset (∑ e : G.edgeSet, (A e : ℂ) • qubitEdgeOp pauliXMatC e.1)) 3 := by
  classical
  let H := ∑ e : G.edgeSet, (A e : ℂ) • qubitEdgeOp pauliXMatC e.1
  let U := qubitTensorPow (n := n) hadamardUnitary
  let eig : (Fin n → Bool) → ℝ := fun z ↦ ∑ e : G.edgeSet, A e *
    Sym2.lift ⟨fun u v ↦ bitSpin (z u) * bitSpin (z v), fun _ _ ↦ mul_comm _ _⟩ e.1
  have hH_herm : H.IsHermitian := isHermitian_sum fun e _ ↦
    isHermitian_smul_real (qubitEdgeOp_isHermitian (pauliBitMat_isHermitian true false) e.1) (A e)
  have hdiag : IsEigenbasisOf H U eig := by
    rw [isEigenbasisOf_iff, Matrix.mul_sum, Matrix.sum_mul]
    have hterm : ∀ e : G.edgeSet, (U : Matrix _ _ ℂ)ᴴ *
        ((A e : ℂ) • qubitEdgeOp pauliXMatC e.1) * (U : Matrix _ _ ℂ) =
        (A e : ℂ) • Matrix.diagonal fun z : Fin n → Bool ↦ (Sym2.lift
          ⟨fun u v ↦ bitSpin (z u) * bitSpin (z v), fun _ _ ↦ mul_comm _ _⟩ e.1 : ℂ) := fun e ↦ by
      rw [Matrix.mul_smul, Matrix.smul_mul, qubitEdgeOp_hadamard_conj, coe_hadamardUnitary,
        hadamardMat_conj_pauliX, qubitEdgeOp_pauliZ_eq_diagonal]
    simp_rw [hterm]; ext a b; by_cases hab : a = b
    · subst hab; simp only [eig, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply_eq, Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun e _ ↦ congrArg ((A e : ℂ) * ·) ?_
      induction e.1 using Sym2.ind with | _ u v => simp
    · simp [Matrix.sum_apply, hab]
  intro hap; rw [specMultiset_eq_map_of_conj_diagonal hH_herm hdiag] at hap
  obtain ⟨v, w, z, hvw, hvz, hwz, heq0⟩ := exists_triple_of_hasMultisetAP_map hap
  let sgn : (Fin n → Bool) → G.edgeSet → ℤ := fun x e ↦
    Sym2.lift ⟨fun u v ↦ bitSpinZ (x u) * bitSpinZ (x v), fun _ _ ↦ mul_comm _ _⟩ e.1
  have hsgn_coe : ∀ x e, (sgn x e : ℝ) =
      Sym2.lift ⟨fun u v ↦ bitSpin (x u) * bitSpin (x v), fun _ _ ↦ mul_comm _ _⟩ e.1 :=
    fun x ⟨e1, _⟩ ↦ by induction e1 using Sym2.ind with | _ p q => simp [sgn]
  have hsum0 : (∑ e : G.edgeSet, (sgn v e + sgn w e - 2 * sgn z e : ℤ) • A e) = 0 := by
    rw [sum_triple_zsmul_eq]; simp_rw [hsgn_coe]; exact heq0
  have hcoeff := Fintype.linearIndependent_iff.mp hA _ hsum0
  have hsgn_mem : ∀ x e, sgn x e = 1 ∨ sgn x e = -1 := fun x ⟨e1, _⟩ ↦ by
    induction e1 using Sym2.ind with | _ p q =>
      rcases bitSpinZ_mem (x p) with h1 | h1 <;> rcases bitSpinZ_mem (x q) with h2 | h2 <;>
        simp [sgn, h1, h2]
  have hedge : ∀ {p q : Fin n}, G.Adj p q →
      bitSpinZ (v p) * bitSpinZ (v q) = bitSpinZ (w p) * bitSpinZ (w q) ∧
        bitSpinZ (w p) * bitSpinZ (w q) = bitSpinZ (z p) * bitSpinZ (z q) := fun {p q} hpq ↦ by
    let e : G.edgeSet := ⟨s(p, q), hpq⟩
    simpa [sgn, e] using
      prod_bitSpinZ_triple (hsgn_mem v e) (hsgn_mem w e) (hsgn_mem z e) (hcoeff e)
  have hprop : ∀ x y : Fin n → Bool,
      (∀ p q, G.Adj p q → bitSpinZ (x p) * bitSpinZ (x q) = bitSpinZ (y p) * bitSpinZ (y q)) →
      ∀ i₀ j, x i₀ = y i₀ → x j = y j := fun x y hadj i₀ j hi₀ ↦ by
    obtain ⟨p⟩ := hG.preconnected i₀ j
    induction p with
    | nil => exact hi₀
    | @cons a b c hab _ ih =>
      apply ih; have heq := hadj a b hab; rw [hi₀] at heq
      have hnz : bitSpinZ (y a) ≠ 0 := by rcases bitSpinZ_mem (y a) with h | h <;> simp [h]
      exact bitSpinZ_injective (mul_left_cancel₀ hnz heq)
  obtain ⟨i₀⟩ := hG.nonempty
  by_cases h1 : v i₀ = w i₀
  · exact hvw (funext fun j ↦ hprop v w (fun p q hpq ↦ (hedge hpq).1) i₀ j h1)
  · by_cases h2 : v i₀ = z i₀
    · exact hvz (funext fun j ↦ hprop v z (fun p q hpq ↦ (hedge hpq).1.trans (hedge hpq).2) i₀ j h2)
    · have h3 : w i₀ = z i₀ := by
        cases hv0 : v i₀ <;> cases hw0 : w i₀ <;> cases hz0 : z i₀ <;>
          first | rfl | exact absurd (hv0.trans hw0.symm) h1 | exact absurd (hv0.trans hz0.symm) h2
      exact hwz (funext fun j ↦ hprop w z (fun p q hpq ↦ (hedge hpq).2) i₀ j h3)

/-- **Proposition (`thm:generic quadratic term`,
`absence_of_long_arithmetic_progression.tex:35-37`)**: for any fixed Hermitian $H_0$ and simple
connected graph $G$, the set of edge weights $A \in \mathbb{R}^{E(G)}$ for which
$H_0 + \sum_{\{u,v\} \in E(G)} A_{uv} X_u X_v$ has a $3$-AP has Lebesgue measure $0$. -/
theorem thm_generic_quadratic_term {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (hG : G.Connected) {H₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH₀ : H₀.IsHermitian) :
    (volume : Measure (G.edgeSet → ℝ))
      {A : G.edgeSet → ℝ |
        HasMultisetAP (specMultiset (H₀ + ∑ e : G.edgeSet,
          (A e : ℂ) • qubitEdgeOp pauliXMatC e.1)) 3} = 0 := by
  obtain ⟨A₀, hA₀⟩ := exists_zLinearIndependent_real_of_finite G.edgeSet
  exact measure_zero_hasMultisetAP_of_affine hH₀
    (fun e : G.edgeSet ↦ qubitEdgeOp_isHermitian (pauliBitMat_isHermitian true false) e.1)
    (prop_generic_quadratic_helper G hG hA₀)

/-- **Corollary (`absence_of_long_arithmetic_progression.tex:39-41`)**: for any simple connected
graph $G$ and fixed $h \in \mathbb{R}$, the transverse-field Ising Hamiltonian
$\sum_{\{u,v\} \in E(G)} A_{uv} Z_u Z_v + h \sum_i X_i$ almost surely has no $3$-AP. -/
theorem cor_ising_connected_graph {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (hG : G.Connected) (h : ℝ) :
    (volume : Measure (G.edgeSet → ℝ))
      {A : G.edgeSet → ℝ |
        HasMultisetAP (specMultiset
          ((∑ e : G.edgeSet, (A e : ℂ) • qubitEdgeOp pauliZMatC e.1) +
            (h : ℂ) • ∑ i : Fin n,
              (pauliSiteX i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) 3} = 0 := by
  let H₀ := (h : ℂ) • ∑ i : Fin n, qubitSiteOp pauliZMatC i
  have hH₀ : H₀.IsHermitian := isHermitian_smul_real
    (isHermitian_sum fun i _ ↦ qubitSiteOp_isHermitian (pauliBitMat_isHermitian false true) i) h
  have hconj : ∀ A : G.edgeSet → ℝ,
      specMultiset ((∑ e : G.edgeSet, (A e : ℂ) • qubitEdgeOp pauliZMatC e.1) +
        (h : ℂ) • ∑ i : Fin n, (pauliSiteX i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
      specMultiset (H₀ + ∑ e : G.edgeSet, (A e : ℂ) • qubitEdgeOp pauliXMatC e.1) := fun A ↦ by
    refine specMultiset_conj_unitary ?_ ?_ (qubitTensorPow (n := n) hadamardUnitary) ?_
    · exact (isHermitian_sum fun e _ ↦ isHermitian_smul_real
        (qubitEdgeOp_isHermitian (pauliBitMat_isHermitian false true) e.1) (A e)).add
        (isHermitian_smul_real (isHermitian_sum fun i _ ↦ pauliSiteX_isHermitian i) h)
    · exact isHermitian_affine hH₀ (fun e : G.edgeSet ↦
        qubitEdgeOp_isHermitian (pauliBitMat_isHermitian true false) e.1) A
    · simp only [H₀, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      rw [add_comm]; congr 1
      · simp_rw [← qubitSiteOp_pauliX_eq_pauliSiteX]
        refine congrArg ((h : ℂ) • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [qubitSiteOp_hadamard_conj, coe_hadamardUnitary, hadamardMat_conj_pauliX]
      · refine Finset.sum_congr rfl fun e _ ↦ congrArg ((A e : ℂ) • ·) ?_
        rw [qubitEdgeOp_hadamard_conj, coe_hadamardUnitary, hadamardMat_conj_pauliZ]
  simp_rw [hconj]; exact thm_generic_quadratic_term G hG hH₀

/-- **Corollary (`absence_of_long_arithmetic_progression.tex:42-44`)**: for any interaction matrix
`A : Fin n → Fin n → ℝ`, the set of transverse fields `h : Fin n → ℝ` for which
$\sum_{i,j} A_{ij} Z_i Z_j + \sum_i h_i X_i$ has a $3$-AP or repeated eigenvalues has Lebesgue
measure $0$. -/
theorem cor_ising_transverse_field {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (volume : Measure (Fin n → ℝ))
      {h : Fin n → ℝ |
        HasMultisetAP (specMultiset
          ((∑ i : Fin n, ∑ j : Fin n, (A i j : ℂ) •
            ((pauliSiteZ i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
              (pauliSiteZ j : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) +
            ∑ i : Fin n, (h i : ℂ) •
              (pauliSiteX i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) 3 ∨
          ¬ HasSimpleSpectrum
            ((∑ i : Fin n, ∑ j : Fin n, (A i j : ℂ) •
              ((pauliSiteZ i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
                (pauliSiteZ j : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) +
              ∑ i : Fin n, (h i : ℂ) •
                (pauliSiteX i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))} = 0 := by
  let H₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    ∑ i : Fin n, ∑ j : Fin n, (A i j : ℂ) •
      ((pauliSiteZ i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (pauliSiteZ j : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
  have hH₀ : H₀.IsHermitian := isHermitian_sum fun i _ ↦ isHermitian_sum fun j _ ↦ by
    rw [← qubitEdgeOp_pauliZ_mk]
    exact isHermitian_smul_real
      (qubitEdgeOp_isHermitian (pauliBitMat_isHermitian false true) s(i, j)) (A i j)
  have hX_ns : ∀ c : ℂ, pauliXMatC ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun c hc ↦ by
    have h01 := congrFun (congrFun hc 0) 1; simp at h01
  have hfield : ∀ h : Fin n → ℝ,
      (∑ i : Fin n, (h i : ℂ) • (pauliSiteX i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
        qubitFieldSum n pauliXMatC h := fun h ↦ by
    simp_rw [qubitFieldSum_def, qubitSiteOp_pauliX_eq_pauliSiteX]
  simp_rw [hfield]
  exact thm_generic_transverse_field hH₀ (pauliBitMat_isHermitian true false) hX_ns

private lemma claim_higher_order_prod_eq_aux :
    ∀ (k : ℕ) {α : Type*} [Fintype α],
      ((1 ≤ k ∧ k < Fintype.card α) ∨ (Fintype.card α = 2 ∧ k = 2) ∨
        (Fintype.card α = 1 ∧ k = 1)) →
      ∀ (v w : α → Bool),
        (∀ S ∈ (Finset.univ : Finset α).powersetCard k,
          (∏ i ∈ S, bitSpin (v i)) = ∏ i ∈ S, bitSpin (w i)) →
        (Odd k → v = w) ∧ (Even k → v = w ∨ v = fun i ↦ !(w i))
  | 0, α, _, hk, _, _, _ => by
    exfalso; rcases hk with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ <;> omega
  | 1, α, _, _, v, w, hprod => by
    classical
    refine ⟨fun _ ↦ funext fun i ↦ ?_, fun hev ↦ absurd hev (by decide)⟩
    have hi := hprod {i} (by simp)
    simp only [Finset.prod_singleton] at hi
    cases hv : v i <;> cases hw : w i <;> simp_all <;> norm_num at hi
  | k + 2, α, _, hk, v, w, hprod => by
    classical
    have hk_pos : 1 ≤ k + 1 := by omega
    have hcard : 2 ≤ Fintype.card α := by rcases hk with ⟨_, hlt⟩ | ⟨h2, _⟩ | ⟨_, h1⟩ <;> omega
    obtain ⟨i₀, _⟩ := Finset.card_pos.mp (by omega : 0 < Fintype.card α)
    have hrec : ∀ (j₀ : α) (u : α → Bool), u j₀ = w j₀ →
        (∀ S ∈ (Finset.univ : Finset α).powersetCard (k + 2),
          (∏ i ∈ S, bitSpin (u i)) = ∏ i ∈ S, bitSpin (w i)) →
        ∀ T ∈ (Finset.univ : Finset {i : α // i ≠ j₀}).powersetCard (k + 1),
          (∏ j ∈ T, bitSpin (u j.1)) = ∏ j ∈ T, bitSpin (w j.1) := by
      intro j₀ u huw hu_prod T hT
      let S : Finset α := insert j₀ (T.image Subtype.val)
      have hj₀_not : j₀ ∉ T.image Subtype.val := fun hm ↦ by
        obtain ⟨⟨j, hj⟩, _, hjeq⟩ := Finset.mem_image.mp hm; exact hj hjeq
      have hS_card : S.card = k + 2 := by
        rw [Finset.mem_powersetCard] at hT
        rw [Finset.card_insert_of_notMem hj₀_not,
          Finset.card_image_of_injective _ Subtype.val_injective, hT.2]
      have hS_prod := hu_prod S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩)
      simp only [S, Finset.prod_insert hj₀_not, huw] at hS_prod
      simpa [Finset.prod_image (fun x _ y _ hxy ↦ Subtype.ext hxy)] using
        mul_left_cancel₀ (bitSpin_ne_zero (w j₀)) hS_prod
    have hcond_sub : ∀ j₀ : α,
        (1 ≤ k + 1 ∧ k + 1 < Fintype.card {i : α // i ≠ j₀}) ∨
          (Fintype.card {i : α // i ≠ j₀} = 2 ∧ k + 1 = 2) ∨
          (Fintype.card {i : α // i ≠ j₀} = 1 ∧ k + 1 = 1) := fun j₀ ↦ by
      have hcard' : Fintype.card {i : α // i ≠ j₀} = Fintype.card α - 1 := by
        simp [Fintype.card_unique]
      rcases hk with ⟨_, hlt⟩ | ⟨h2, hk2⟩ | ⟨_, hk1⟩
      · left; exact ⟨hk_pos, by omega⟩
      · right; right; omega
      · omega
    by_cases hpar : Odd (k + 2)
    · refine ⟨fun _ ↦ ?_, fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hpar)⟩
      have hev1 : Even (k + 1) := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hpar)
      have hex_eq : ∃ j₀ : α, v j₀ = w j₀ := by
        by_contra hall; push Not at hall
        have hlt_card : k + 2 ≤ Fintype.card α := by
          rcases hk with ⟨_, hlt⟩ | ⟨_, h2⟩ | ⟨_, h1⟩ <;> omega
        obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
          (s := (Finset.univ : Finset α)) (by simpa using hlt_card)
        have hS_prod := hprod S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩)
        have hneg : ∀ i ∈ S, bitSpin (v i) = -bitSpin (w i) := fun i _ ↦ by
          have hne := hall i; cases hv : v i <;> cases hw : w i <;> simp_all
        rw [Finset.prod_congr rfl hneg, Finset.prod_neg, hS, hpar.neg_one_pow, neg_one_mul]
          at hS_prod
        have hnz : (∏ i ∈ S, bitSpin (w i)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦ bitSpin_ne_zero (w i)
        exact hnz (by linarith)
      obtain ⟨j₀, hj₀⟩ := hex_eq
      have ih := claim_higher_order_prod_eq_aux (k + 1) (α := {i : α // i ≠ j₀}) (hcond_sub j₀)
        (fun j ↦ v j.1) (fun j ↦ w j.1) (hrec j₀ v hj₀ hprod)
      rcases ih.2 hev1 with hsame | hflip
      · exact funext fun i ↦ if hi : i = j₀ then hi ▸ hj₀ else congrFun hsame ⟨i, hi⟩
      · exfalso
        have hlt_sub : k + 2 ≤ Fintype.card {i : α // i ≠ j₀} := by
          have hcard' : Fintype.card {i : α // i ≠ j₀} = Fintype.card α - 1 := by
            simp [Fintype.card_unique]
          rcases hk with ⟨_, hlt⟩ | ⟨_, hk2⟩ | ⟨_, h1⟩
          · omega
          · exact absurd hpar (Nat.not_odd_iff_even.mpr (by rw [hk2]; decide))
          · omega
        obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq
          (s := (Finset.univ : Finset {i : α // i ≠ j₀})) (by simpa using hlt_sub)
        have hS_prod := hprod (T.image Subtype.val)
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            by rw [Finset.card_image_of_injective _ Subtype.val_injective, hT]⟩)
        have hflip' : ∀ j : {i : α // i ≠ j₀}, bitSpin (v j.1) = -bitSpin (w j.1) := fun j ↦ by
          have hj := congrFun hflip j; cases hw : w j.1 <;> simp [hj, hw]
        simp only [Finset.prod_image (fun x _ y _ hxy ↦ Subtype.ext hxy)] at hS_prod
        rw [Finset.prod_congr rfl (fun j _ ↦ hflip' j), Finset.prod_neg, hT,
          hpar.neg_one_pow, neg_one_mul] at hS_prod
        have hnz : (∏ j ∈ T, bitSpin (w j.1)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ bitSpin_ne_zero (w j.1)
        exact hnz (by linarith)
    · have hev : Even (k + 2) := Nat.not_odd_iff_even.mp hpar
      refine ⟨fun hodd ↦ absurd hodd hpar, fun _ ↦ ?_⟩
      have hodd1 : Odd (k + 1) := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
      by_cases hi₀ : v i₀ = w i₀
      · left; have ih := claim_higher_order_prod_eq_aux (k + 1) (α := {i : α // i ≠ i₀})
          (hcond_sub i₀) (fun j ↦ v j.1) (fun j ↦ w j.1) (hrec i₀ v hi₀ hprod)
        exact funext fun i ↦ if hi : i = i₀ then hi ▸ hi₀ else congrFun (ih.1 hodd1) ⟨i, hi⟩
      · right; let v' : α → Bool := fun i ↦ !(v i)
        have hv'i₀ : v' i₀ = w i₀ := by cases hv : v i₀ <;> cases hw : w i₀ <;> simp_all [v']
        have hv'_prod : ∀ S ∈ (Finset.univ : Finset α).powersetCard (k + 2),
            (∏ i ∈ S, bitSpin (v' i)) = ∏ i ∈ S, bitSpin (w i) := fun S hS ↦ by
          have hflip : ∀ i ∈ S, bitSpin (v' i) = -bitSpin (v i) := fun i _ ↦ by
            cases hvi : v i <;> simp [v', hvi]
          rw [Finset.prod_congr rfl hflip, Finset.prod_neg, (Finset.mem_powersetCard.mp hS).2,
            hev.neg_one_pow, one_mul]
          exact hprod S hS
        have ih := claim_higher_order_prod_eq_aux (k + 1) (α := {i : α // i ≠ i₀}) (hcond_sub i₀)
          (fun j ↦ v' j.1) (fun j ↦ w j.1) (hrec i₀ v' hv'i₀ hv'_prod)
        funext i; by_cases hi : i = i₀
        · subst hi; cases hv : v i <;> cases hw : w i <;> simp_all
        · have hj := congrFun (ih.1 hodd1) ⟨i, hi⟩; cases hv : v i <;> simp_all [v']

/-- Inductive Claim (`absence_of_long_arithmetic_progression.tex:129-131`), proved for the valid
regime `(1 ≤ k ∧ k < n) ∨ (n = 2 ∧ k = 2)`. -/
lemma claim_higher_order_prod_eq {n k : ℕ}
    (hnk : (1 ≤ k ∧ k < n) ∨ (n = 2 ∧ k = 2)) (v w : Fin n → Bool)
    (hprod : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∏ i ∈ S, bitSpin (v i)) = ∏ i ∈ S, bitSpin (w i)) :
    (Odd k → v = w) ∧ (Even k → v = w ∨ v = fun i ↦ !(w i)) := by
  have hk' : (1 ≤ k ∧ k < Fintype.card (Fin n)) ∨ (Fintype.card (Fin n) = 2 ∧ k = 2) ∨
      (Fintype.card (Fin n) = 1 ∧ k = 1) := by
    rcases hnk with h | h <;> [left; (right; left)] <;> simpa [Fintype.card_fin] using h
  exact claim_higher_order_prod_eq_aux k hk' v w hprod

/-- Helper proposition (`absence_of_long_arithmetic_progression.tex:120-122`), under the sharp
hypothesis `n < 2 ∨ (1 ≤ k ∧ k < n) ∨ (n = 2 ∧ k = 2)`. -/
lemma prop_generic_higher_order_helper {n k : ℕ}
    (hnk : n < 2 ∨ (1 ≤ k ∧ k < n) ∨ (n = 2 ∧ k = 2))
    {A : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → ℝ}
    (hA : LinearIndependent ℤ A) :
    ¬ HasMultisetAP
      (specMultiset (pauliXProdSum ((Finset.univ : Finset (Fin n)).powersetCard k) A)) 3 := by
  let S_set := (Finset.univ : Finset (Fin n)).powersetCard k
  intro hap; rw [specMultiset_pauliXProdSum S_set A] at hap
  obtain ⟨v, w, z, hvw, hvz, hwz, heq0⟩ := exists_triple_of_hasMultisetAP_map hap
  rcases hnk with hn2 | hnk'
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · exact hvz (Subsingleton.elim v z)
    · by_cases h0 : v 0 = w 0
      · exact hvw (funext fun i ↦ (Fin.eq_zero i).symm ▸ h0)
      · by_cases h1 : v 0 = z 0
        · exact hvz (funext fun i ↦ (Fin.eq_zero i).symm ▸ h1)
        · exact hwz (funext fun i ↦ by
            rw [Fin.eq_zero i]
            cases hv0 : v 0 <;> cases hw0 : w 0 <;> cases hz0 : z 0 <;> simp_all)
  · let pZ : (Fin n → Bool) → S_set → ℤ := fun x S ↦ ∏ i ∈ S.1, bitSpinZ (x i)
    have hpZ_coe : ∀ x S, (pZ x S : ℝ) = ∏ i ∈ S.1, bitSpin (x i) := fun x S ↦ by simp [pZ]
    have hsum0 : (∑ S : S_set, (pZ v S + pZ w S - 2 * pZ z S : ℤ) • A S) = 0 := by
      rw [sum_triple_zsmul_eq]; simp_rw [hpZ_coe]; exact heq0
    have hcoeff := Fintype.linearIndependent_iff.mp hA _ hsum0
    have hprods : ∀ S ∈ S_set,
        (∏ i ∈ S, bitSpin (v i)) = (∏ i ∈ S, bitSpin (w i)) ∧
        (∏ i ∈ S, bitSpin (w i)) = (∏ i ∈ S, bitSpin (z i)) := fun S hS ↦ by
      have h := prod_bitSpinZ_triple
        (prod_bitSpinZ_mem S v) (prod_bitSpinZ_mem S w) (prod_bitSpinZ_mem S z) (hcoeff ⟨S, hS⟩)
      exact ⟨by simpa [pZ, ← hpZ_coe] using congrArg (Int.cast (R := ℝ)) h.1,
        by simpa [pZ, ← hpZ_coe] using congrArg (Int.cast (R := ℝ)) h.2⟩
    have hvw_c := claim_higher_order_prod_eq hnk' v w fun S hS ↦ (hprods S hS).1
    have hvz_c := claim_higher_order_prod_eq hnk' v z fun S hS ↦
      (hprods S hS).1.trans (hprods S hS).2
    rcases Nat.even_or_odd k with hev | hodd
    · have hvw_f := (hvw_c.2 hev).resolve_left hvw
      have hvz_f := (hvz_c.2 hev).resolve_left hvz
      exact hwz (funext fun i ↦ by
        have hi := congrFun (hvw_f.symm.trans hvz_f) i
        cases hz_i : z i <;> cases hw_i : w i <;> simp_all)
    · exact hvw (hvw_c.1 hodd)

/-- **Proposition (`thm:generic higher order term`,
`absence_of_long_arithmetic_progression.tex:31-33`)**, repaired with
`n < 2 ∨ (1 ≤ k ∧ k < n) ∨ (n = 2 ∧ k = 2)`: the set of $k$-local couplings
$A \in \mathbb{R}^{\binom{[n]}{k}}$ for which $H_0 + \sum_{|S|=k} A_S \prod_{i \in S} X_i$ has a
$3$-AP has Lebesgue measure $0$. -/
theorem thm_generic_higher_order_term {n k : ℕ}
    (hnk : n < 2 ∨ (1 ≤ k ∧ k < n) ∨ (n = 2 ∧ k = 2))
    {H₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH₀ : H₀.IsHermitian) :
    (volume : Measure (↥((Finset.univ : Finset (Fin n)).powersetCard k) → ℝ))
      {A : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → ℝ |
        HasMultisetAP (specMultiset (H₀ +
          pauliXProdSum ((Finset.univ : Finset (Fin n)).powersetCard k) A)) 3} = 0 := by
  let S_set := (Finset.univ : Finset (Fin n)).powersetCard k
  obtain ⟨A₀, hA₀⟩ := exists_zLinearIndependent_real_of_finite S_set
  have hA₀' := prop_generic_higher_order_helper hnk hA₀
  rw [pauliXProdSum_def] at hA₀'
  simp_rw [pauliXProdSum_def]
  exact measure_zero_hasMultisetAP_of_affine hH₀
    (fun S : S_set ↦ qubitSiteProd_isHermitian
      (pauliBitMat_true_false ▸ pauliBitMat_isHermitian true false) S.1) hA₀'

private lemma qubitSiteOp_pauliZ_entry {n : ℕ} (i : Fin n) (a b : Fin n → Bool) :
    qubitSiteOp pauliZMatC i a b = if a = b then (bitSpin (a i) : ℂ) else 0 := by
  have h := congrFun (congrFun (qubitSiteProd_pauliZ_eq_diagonal ({i} : Finset (Fin n))) a) b
  have hsq : qubitSiteOp pauliZMatC i = qubitSiteProd pauliZMatC ({i} : Finset (Fin n)) := by
    rw [qubitSiteOp_def, qubitSiteProd_def]; congr 1; funext j; by_cases hj : j = i <;> simp [hj]
  rw [hsq, h]; simp [Matrix.diagonal_apply]

private lemma pauliSiteX_sum_two_hermitian :
    ((pauliSiteX (0 : Fin 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
      (2 : ℂ) • (pauliSiteX (1 : Fin 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)).IsHermitian :=
  (pauliSiteX_isHermitian (0 : Fin 2)).add (isHermitian_smul_real (pauliSiteX_isHermitian 1) 2)

/-- Counterexample predicate for `thm:generic higher order term`: `H₀` is Hermitian, and for
every `k`-local Pauli-`X` coupling `A` the Hamiltonian `H₀ + ∑_{|S|=k} A_S ∏_{i ∈ S} X_i` has a
proper (hence multiset) 3-AP in its spectrum, so the 3-AP locus has nonzero Lebesgue measure. -/
def higherOrderCounterexampleProp (n k : ℕ)
    (H₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  let S_set := (Finset.univ : Finset (Fin n)).powersetCard k
  let H := fun A : S_set → ℝ ↦ H₀ + pauliXProdSum S_set A
  H₀.IsHermitian ∧
    (∀ A : S_set → ℝ,
      HasProperAP (specFinset (H A) : Set ℝ) 3 ∧ HasMultisetAP (specMultiset (H A)) 3) ∧
    (volume : Measure (S_set → ℝ))
      {A : S_set → ℝ | HasProperAP (specFinset (H A) : Set ℝ) 3} ≠ 0 ∧
    (volume : Measure (S_set → ℝ))
      {A : S_set → ℝ | HasMultisetAP (specMultiset (H A)) 3} ≠ 0

lemma higherOrderCounterexampleProp_iff (n k : ℕ)
    (H₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    higherOrderCounterexampleProp n k H₀ ↔
      H₀.IsHermitian ∧
        (∀ A : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → ℝ,
          HasProperAP (specFinset (H₀ + pauliXProdSum _ A) : Set ℝ) 3 ∧
            HasMultisetAP (specMultiset (H₀ + pauliXProdSum _ A)) 3) ∧
        (volume : Measure (↥((Finset.univ : Finset (Fin n)).powersetCard k) → ℝ))
          {A | HasProperAP (specFinset (H₀ + pauliXProdSum _ A) : Set ℝ) 3} ≠ 0 ∧
        (volume : Measure (↥((Finset.univ : Finset (Fin n)).powersetCard k) → ℝ))
          {A | HasMultisetAP (specMultiset (H₀ + pauliXProdSum _ A)) 3} ≠ 0 := by
  rfl

private lemma higherOrder_counterexample_of_properAP {n k : ℕ}
    {H₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH₀ : H₀.IsHermitian)
    (hprop : ∀ A : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → ℝ,
      HasProperAP (specFinset (H₀ +
        pauliXProdSum ((Finset.univ : Finset (Fin n)).powersetCard k) A) : Set ℝ) 3) :
    higherOrderCounterexampleProp n k H₀ := by
  let S_set := (Finset.univ : Finset (Fin n)).powersetCard k
  let H := fun A : S_set → ℝ ↦ H₀ + pauliXProdSum S_set A
  have : Measure.IsAddHaarMeasure (volume : Measure (S_set → ℝ)) := isAddHaarMeasure_volume_pi S_set
  refine ⟨hH₀, fun A ↦ ⟨hprop A, hasMultisetAP_specMultiset_of_hasProperAP (hprop A)⟩, ?_, ?_⟩
  · have hset : {A : S_set → ℝ | HasProperAP (specFinset (H A) : Set ℝ) 3} = Set.univ := by
      ext A; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact hprop A
    rw [hset]; exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty
  · have hset : {A : S_set → ℝ | HasMultisetAP (specMultiset (H A)) 3} = Set.univ := by
      ext A; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hasMultisetAP_specMultiset_of_hasProperAP (hprop A)
    rw [hset]; exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty

/-- Counterexample for `thm:generic higher order term` when `n = 2, k = 0`:
for `H₀ = X₀ + 2 X₁`, every `A` yields a proper 3-AP in `specFinset` (and multiset 3-AP in
`specMultiset`), so the 3-AP locus has nonzero Lebesgue measure. -/
theorem genericHigherOrder_counterexample_k_zero :
    higherOrderCounterexampleProp 2 0
      ((pauliSiteX (0 : Fin 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
        (2 : ℂ) • (pauliSiteX (1 : Fin 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) := by
  refine higherOrder_counterexample_of_properAP pauliSiteX_sum_two_hermitian fun A ↦ ?_
  let S_set := (Finset.univ : Finset (Fin 2)).powersetCard 0
  let s0 : S_set := ⟨∅, Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, Finset.card_empty⟩⟩
  have : Subsingleton S_set := ⟨fun x y ↦ Subtype.ext (by
    rw [Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp x.2).2,
      Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp y.2).2])⟩
  let H₀ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
    (pauliSiteX (0 : Fin 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
      (2 : ℂ) • (pauliSiteX (1 : Fin 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
  let d : (Fin 2 → Bool) → ℝ := fun z ↦ bitSpin (z 0) + 2 * bitSpin (z 1) + A s0
  have hdiag : IsEigenbasisOf (H₀ + pauliXProdSum S_set A)
      (qubitTensorPow (n := 2) hadamardUnitary) d := by
    rw [isEigenbasisOf_iff, pauliXProdSum_def, Fintype.sum_subsingleton _ s0, qubitSiteProd_def]
    simp only [s0, Finset.notMem_empty, ↓reduceIte, qubitTensorProd_one]
    have hU1 : (qubitTensorPow (n := 2) hadamardUnitary : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)ᴴ *
        (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
        (qubitTensorPow (n := 2) hadamardUnitary : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (qubitTensorPow (n := 2) hadamardUnitary).2
    dsimp only [H₀]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [← qubitSiteOp_pauliX_eq_pauliSiteX, ← qubitSiteOp_pauliX_eq_pauliSiteX,
      qubitSiteOp_hadamard_conj, qubitSiteOp_hadamard_conj, coe_hadamardUnitary,
      hadamardMat_conj_pauliX, hU1]
    ext a b; by_cases hab : a = b <;> simp [d, s0, hab, qubitSiteOp_pauliZ_entry]
  dsimp only [H₀] at hdiag
  have hmem := mem_specFinset_of_isEigenbasisOf
    (pauliSiteX_sum_two_hermitian.add (pauliXProdSum_isHermitian _ A)) hdiag
  rw [hasProperAP_iff]; refine ⟨A s0 - 3, 2, by norm_num, fun m ↦ ?_⟩
  fin_cases m
  · convert hmem ![true, true] using 1; simp [d]; ring
  · convert hmem ![false, true] using 1; simp [d]; ring
  · convert hmem ![true, false] using 1; simp [d]; ring

/-- Counterexample for `thm:generic higher order term` when `n = 2, k = 3` (`k > n`):
the parameter space is a point (`volume Set.univ = 1 ≠ 0`) and `H₀ = X₀ + 2 X₁` has proper 3-AP
`(-3, -1, 1)`. -/
theorem genericHigherOrder_counterexample_k_gt_n :
    higherOrderCounterexampleProp 2 3
      ((pauliSiteX (0 : Fin 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
        (2 : ℂ) • (pauliSiteX (1 : Fin 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) ∧
      (volume : Measure (↥((Finset.univ : Finset (Fin 2)).powersetCard 3) → ℝ)) Set.univ = 1 := by
  let H₀ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
    (pauliSiteX (0 : Fin 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
      (2 : ℂ) • (pauliSiteX (1 : Fin 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
  let S_set := (Finset.univ : Finset (Fin 2)).powersetCard 3
  have hS_empty : IsEmpty S_set := ⟨fun s ↦ by
    have h := (Finset.mem_powersetCard.mp s.2).2
    have hle := Finset.card_le_univ s.1
    simp at hle; omega⟩
  have hprop : ∀ A : S_set → ℝ,
      HasProperAP (specFinset (H₀ + pauliXProdSum S_set A) : Set ℝ) 3 := fun A ↦ by
    let d : (Fin 2 → Bool) → ℝ := fun z ↦ bitSpin (z 0) + 2 * bitSpin (z 1)
    have hHA : H₀ + pauliXProdSum S_set A = H₀ := by simp [pauliXProdSum_def]
    have hdiag : IsEigenbasisOf H₀ (qubitTensorPow (n := 2) hadamardUnitary) d := by
      rw [isEigenbasisOf_iff]; dsimp only [H₀]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← qubitSiteOp_pauliX_eq_pauliSiteX, ← qubitSiteOp_pauliX_eq_pauliSiteX,
        qubitSiteOp_hadamard_conj, qubitSiteOp_hadamard_conj, coe_hadamardUnitary,
        hadamardMat_conj_pauliX]
      ext a b; by_cases hab : a = b <;> simp [d, hab, qubitSiteOp_pauliZ_entry]
    rw [hHA]; dsimp only [H₀] at hdiag ⊢
    have hmem := mem_specFinset_of_isEigenbasisOf pauliSiteX_sum_two_hermitian hdiag
    rw [hasProperAP_iff]; refine ⟨-3, 2, by norm_num, fun m ↦ ?_⟩
    fin_cases m
    · convert hmem ![true, true] using 1; simp [d]; norm_num
    · convert hmem ![false, true] using 1; simp [d]; norm_num
    · convert hmem ![true, false] using 1; simp [d]; norm_num
  refine ⟨higherOrder_counterexample_of_properAP pauliSiteX_sum_two_hermitian hprop, ?_⟩
  rw [volume_pi, Measure.pi_univ, Finset.univ_eq_empty_iff.mpr hS_empty, Finset.prod_empty]

/-- Counterexample for `thm:generic higher order term` when `n = 3, k = 3`:
for `H₀ = -X₀ - 2 X₁`, every coupling `a : ℝ` gives eigenvalues `{a - 3, a - 1, a + 1, a + 3}`
containing the proper 3-AP `(a - 3, a - 1, a + 1)`, so the 3-AP locus has nonzero Lebesgue
measure. -/
theorem genericHigherOrder_counterexample_k_eq_n :
    higherOrderCounterexampleProp 3 3
      (-(pauliSiteX (0 : Fin 3) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) -
        (2 : ℂ) • (pauliSiteX (1 : Fin 3) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) := by
  let H₀ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
    -(pauliSiteX (0 : Fin 3) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) -
      (2 : ℂ) • (pauliSiteX (1 : Fin 3) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
  have hH₀ : H₀.IsHermitian :=
    (pauliSiteX_isHermitian 0).neg.sub (isHermitian_smul_real (pauliSiteX_isHermitian 1) 2)
  refine higherOrder_counterexample_of_properAP hH₀ fun A ↦ ?_
  let S_set := (Finset.univ : Finset (Fin 3)).powersetCard 3
  let sU : S_set := ⟨Finset.univ, Finset.mem_powersetCard.mpr ⟨Finset.Subset.rfl, by simp⟩⟩
  have : Subsingleton S_set := ⟨fun x y ↦ Subtype.ext (by
    rw [Finset.eq_univ_of_card x.1 (by simpa using (Finset.mem_powersetCard.mp x.2).2),
      Finset.eq_univ_of_card y.1 (by simpa using (Finset.mem_powersetCard.mp y.2).2)])⟩
  let d : (Fin 3 → Bool) → ℝ := fun z ↦
    -bitSpin (z 0) - 2 * bitSpin (z 1) + A sU * (bitSpin (z 0) * bitSpin (z 1) * bitSpin (z 2))
  have hdiag : IsEigenbasisOf (H₀ + pauliXProdSum S_set A)
      (qubitTensorPow (n := 3) hadamardUnitary) d := by
    rw [isEigenbasisOf_iff, pauliXProdSum_def, Fintype.sum_subsingleton _ sU]
    dsimp only [H₀]
    simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [← qubitSiteOp_pauliX_eq_pauliSiteX, ← qubitSiteOp_pauliX_eq_pauliSiteX,
      qubitSiteOp_hadamard_conj, qubitSiteOp_hadamard_conj, qubitSiteProd_hadamard_conj,
      coe_hadamardUnitary, hadamardMat_conj_pauliX, qubitSiteProd_pauliZ_eq_diagonal]
    ext a b; by_cases hab : a = b
    · subst hab
      simp only [d, sU, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        qubitSiteOp_pauliZ_entry, Matrix.diagonal_apply_eq, ↓reduceIte, Fin.prod_univ_three,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      ring
    · simp [hab, qubitSiteOp_pauliZ_entry]
  have hmem := mem_specFinset_of_isEigenbasisOf (hH₀.add (pauliXProdSum_isHermitian _ A)) hdiag
  dsimp only [H₀] at hmem
  rw [hasProperAP_iff]; refine ⟨A sU - 3, 2, by norm_num, fun m ↦ ?_⟩
  fin_cases m
  · convert hmem ![false, false, false] using 1; simp [d]; ring
  · convert hmem ![true, false, true] using 1; simp [d]; ring
  · convert hmem ![false, true, true] using 1; simp [d]; ring

end GenericAPTheorems

end Papers.arxiv_2510_07267
