module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divya Acharya, Prasanna Poojary, Vadiraja
   Bhatta G. R, "Reversible and Reversible-Complement Double Cyclic Codes over F4+vF4 and its
   Application to DNA Codes", arXiv:2512.13295v1, https://arxiv.org/abs/2512.13295v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13295.DNACodes
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

/-!
# GC Weight and Extended Gray Map Weight Formula

Formalization of Section 6 of Acharya, Poojary, and Bhatta G. R on the GC content
(GC weight) of DNA double cyclic codes over `F4v = F₄ + vF₄`:

1. The Hamming weight enumerator `hammingWeightEnumerator` of an `F4v`-double code (`W_C(x)`),
   linked to the canonical `TauCeti` polynomial `Set.weightPolynomial` via
   `hammingWeightEnumerator_eq_weightPolynomial`.
2. The extended Gray `F4`-linear isomorphism `extendedGrayPairEquiv` (with explicit coordinate
   evaluation `extendedGrayPairEquiv_apply`) and its flattened vector form
   `extendedGrayVecEquiv : (Fin m → F4v) × (Fin n → F4v) ≃ₗ[F4] (Fin (2 * m + 2 * n) → F4)`.
3. The GC weight `gcWeight` counting `G` and `C` nucleotides in `thetaMap m n ζ`, together with
   the zero-count and one-count identities (`countZeroVec_eq_sub_hammingNorm`,
   `countOneVec_eq_sub_hammingNorm_add_one`, `gcWeight_eq_sub_count_zero_one`) and the exact
   Hamming weight formula `gcWeight_eq_hammingNorm_add_sub`.
4. The GC weight enumerator polynomial theorem `gcWeightEnumerator_eq_sum_extendedGray` expressing
   `W_{GC}(C)` over the extended Gray image `Φ(C)`, plus the concrete length-`(2, 2)` witness
   `example_gcWeight_nondegenerate`.

## Main declarations

* `Papers.arxiv_2512_13295.gcWeightBase`, `Papers.arxiv_2512_13295.gcWeightDNA`,
  `Papers.arxiv_2512_13295.gcWeight`.
* `Papers.arxiv_2512_13295.hammingWeightDouble`,
  `Papers.arxiv_2512_13295.hammingWeightEnumerator`,
  `Papers.arxiv_2512_13295.hammingWeightEnumerator_eq_weightPolynomial`.
* `Papers.arxiv_2512_13295.extendedGrayPairEquiv`,
  `Papers.arxiv_2512_13295.extendedGrayPairEquiv_apply`,
  `Papers.arxiv_2512_13295.extendedGrayVecEquiv`.
* `Papers.arxiv_2512_13295.countZeroVec`, `Papers.arxiv_2512_13295.countOneVec`,
  `Papers.arxiv_2512_13295.countZeroVec_eq_sub_hammingNorm`,
  `Papers.arxiv_2512_13295.countOneVec_eq_sub_hammingNorm_add_one`,
  `Papers.arxiv_2512_13295.gcWeight_eq_sub_count_zero_one`,
  `Papers.arxiv_2512_13295.gcWeight_eq_hammingNorm_add_sub`.
* `Papers.arxiv_2512_13295.gcWeightEnumerator`,
  `Papers.arxiv_2512_13295.gcWeightEnumerator_eq_sum_extendedGray`,
  `Papers.arxiv_2512_13295.example_gcWeight_nondegenerate`.

## Source correspondence

* `DNA_Codes.tex`:
  `\label{Sec6}`, `\label{thm9}`.
-/

public section

namespace Papers.arxiv_2512_13295

open CodingTheory Finset Polynomial TauCeti
open scoped Papers.arxiv_2512_13295

/-! ### GC weight and Hamming weight enumerator -/

/-- GC indicator weight of a single DNA base: `1` for guanine (`G`) or cytosine (`C`), and `0` for
adenine (`A`) or thymine (`T`), defined from `InformationTheory.Coding.Nucleotide.isGC`. -/
@[expose] def gcWeightBase (b : DNABase) : ℕ :=
  if b.isGC then 1 else 0

@[simp] theorem gcWeightBase_A : gcWeightBase .A = 0 := rfl
@[simp] theorem gcWeightBase_T : gcWeightBase .T = 0 := rfl
@[simp] theorem gcWeightBase_G : gcWeightBase .G = 1 := rfl
@[simp] theorem gcWeightBase_C : gcWeightBase .C = 1 := rfl

/-- Total GC weight of a DNA double word in `S_{D_4}^{2m} × S_{D_4}^{2n}`, defined via the
canonical `InformationTheory.Coding.gcContent` on both strands. -/
def gcWeightDNA {m n : ℕ} (y : DNADoubleWord m n) : ℕ :=
  InformationTheory.Coding.gcContent y.1 + InformationTheory.Coding.gcContent y.2

private lemma gcContent_eq_sum_gcWeightBase {k : ℕ}
    (c : InformationTheory.Coding.DNAWord k) :
    InformationTheory.Coding.gcContent c = ∑ i : Fin k, gcWeightBase (c i) := by
  rw [InformationTheory.Coding.gcContent_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [gcWeightBase]

/-- The GC weight `W_{GC}(ζ)` of a double codeword `ζ ∈ (Fin m → F4v) × (Fin n → F4v)`, equal to
the number of `G` and `C` nucleotides in its DNA encoding `thetaMap m n ζ`. -/
@[expose] noncomputable def gcWeight {m n : ℕ} (ζ : (Fin m → F4v) × (Fin n → F4v)) : ℕ :=
  gcWeightDNA (thetaMap m n ζ)

/-- Defining equation for `gcWeight`. -/
theorem gcWeight_def {m n : ℕ} (ζ : (Fin m → F4v) × (Fin n → F4v)) :
    gcWeight ζ = gcWeightDNA (thetaMap m n ζ) := (rfl)

/-- Total Hamming weight `W_H(w)` of a double codeword `w ∈ (Fin m → F4v) × (Fin n → F4v)`. -/
@[expose] noncomputable def hammingWeightDouble {m n : ℕ} (w : (Fin m → F4v) × (Fin n → F4v)) : ℕ :=
  hammingNorm w.1 + hammingNorm w.2

/-- Defining equation for `hammingWeightDouble`. -/
theorem hammingWeightDouble_def {m n : ℕ} (w : (Fin m → F4v) × (Fin n → F4v)) :
    hammingWeightDouble w = hammingNorm w.1 + hammingNorm w.2 := (rfl)

/-- Finite enumeration structure on an `F4v`-double linear code `C`. -/
noncomputable scoped instance instFintypeRDoubleLinearCode {m n : ℕ} (C : RDoubleLinearCode m n) :
    Fintype C :=
  Fintype.ofFinite C

/-- The Hamming weight enumerator polynomial `W_C(x) = ∑_{ζ ∈ C} x^{W_H(ζ)}` of an `F4v`-double
linear code `C`. -/
@[expose] noncomputable def hammingWeightEnumerator {m n : ℕ} (C : RDoubleLinearCode m n) : ℤ[X] :=
  ∑ ζ : C, (X : ℤ[X]) ^ hammingWeightDouble ζ.1

/-- Defining equation for `hammingWeightEnumerator`. -/
theorem hammingWeightEnumerator_def {m n : ℕ} (C : RDoubleLinearCode m n) :
    hammingWeightEnumerator C = ∑ ζ : C, (X : ℤ[X]) ^ hammingWeightDouble ζ.1 := (rfl)

/-- The Hamming weight enumerator `hammingWeightEnumerator C` equals the canonical `TauCeti`
one-variable weight polynomial `Set.weightPolynomial` of the concatenated code under
`doubleSumEquiv F4v m n`. -/
theorem hammingWeightEnumerator_eq_weightPolynomial {m n : ℕ} (C : RDoubleLinearCode m n) :
    hammingWeightEnumerator C =
      Set.weightPolynomial
        (doubleSumEquiv F4v m n '' (C : Set ((Fin m → F4v) × (Fin n → F4v)))) := by
  let S : Set (Fin m ⊕ Fin n → F4v) :=
    doubleSumEquiv F4v m n '' (C : Set ((Fin m → F4v) × (Fin n → F4v)))
  have hS : S.Finite := Set.toFinite S
  have hcard_eq : hS.toFinset =
      (Finset.univ : Finset C).image (fun ζ : C ↦ doubleSumEquiv F4v m n ζ.1) := by
    ext x
    simp [S]
  have hinj : Function.Injective (fun ζ : C ↦ doubleSumEquiv F4v m n ζ.1) :=
    fun ζ₁ ζ₂ h ↦ Subtype.ext ((doubleSumEquiv F4v m n).injective h)
  rw [Set.weightPolynomial_def]
  change _ = ∑ w ∈ Finset.range (Fintype.card (Fin m ⊕ Fin n) + 1),
    Polynomial.monomial w (S.weightDistribution w : ℤ)
  have hpoly : ∑ w ∈ Finset.range (Fintype.card (Fin m ⊕ Fin n) + 1),
      Polynomial.monomial w (S.weightDistribution w : ℤ) =
      ∑ x ∈ hS.toFinset, (X : ℤ[X]) ^ hammingNorm x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := hammingNorm)
      (t := Finset.range (Fintype.card (Fin m ⊕ Fin n) + 1))
      fun x _ ↦ Finset.mem_range_succ_iff.mpr hammingNorm_le_card_fintype]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2],
      Finset.sum_const, nsmul_eq_mul, ← Set.weightDistribution_eq_card_filter hS w,
      ← Polynomial.C_mul_X_pow_eq_monomial, map_natCast]
  rw [hpoly, hcard_eq, Finset.sum_image (fun _ _ _ _ h ↦ hinj h), hammingWeightEnumerator_def]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [CodingTheory.doubleSumEquiv_apply, TauCeti.hammingNorm_sumElim, hammingWeightDouble_def]

/-! ### Extended Gray map `Φ : R^m × R^n → F₄^{2m+2n}` -/

/-- Blockwise Gray `F4`-linear isomorphism `(Fin k → F4v) ≃ₗ[F4] (Fin k → F4) × (Fin k → F4)`. -/
noncomputable def blockGrayEquiv (k : ℕ) :
    (Fin k → F4v) ≃ₗ[F4] (Fin k → F4) × (Fin k → F4) where
  toFun u := (fun i ↦ (grayEquiv (u i)).1, fun i ↦ (grayEquiv (u i)).2)
  invFun p i := grayEquiv.symm (p.1 i, p.2 i)
  left_inv u := funext fun i ↦ grayEquiv.symm_apply_apply (u i)
  right_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp only [grayEquiv_symm_apply, grayEquiv_mkF4v]
      calc p.2 i + (p.1 i + p.2 i) = p.1 i + (p.2 i + p.2 i) := by ring
        _ = p.1 i := by rw [add_self_f4, add_zero]
    · simp
  map_add' u₁ u₂ := Prod.ext (funext fun i ↦ by simp) (funext fun i ↦ by simp)
  map_smul' c u := Prod.ext (funext fun i ↦ by simp) (funext fun i ↦ by simp)

/-- The extended Gray `F4`-linear isomorphism
`((Fin m → F4v) × (Fin n → F4v)) ≃ₗ[F4] (((Fin m → F4) × (Fin n → F4)) ×
  ((Fin m → F4) × (Fin n → F4)))`
sending `((a_{1,i} + v b_{1,i}) | (a_{2,j} + v b_{2,j}))` to
`((a_{1,i} + b_{1,i} | a_{2,j} + b_{2,j}), (a_{1,i} | a_{2,j}))`. -/
noncomputable def extendedGrayPairEquiv (m n : ℕ) :
    ((Fin m → F4v) × (Fin n → F4v)) ≃ₗ[F4]
      (((Fin m → F4) × (Fin n → F4)) × ((Fin m → F4) × (Fin n → F4))) where
  toFun w := (((blockGrayEquiv m w.1).1, (blockGrayEquiv n w.2).1),
    ((blockGrayEquiv m w.1).2, (blockGrayEquiv n w.2).2))
  invFun p := ((blockGrayEquiv m).symm (p.1.1, p.2.1), (blockGrayEquiv n).symm (p.1.2, p.2.2))
  left_inv w := Prod.ext
    (by exact (blockGrayEquiv m).symm_apply_apply w.1)
    (by exact (blockGrayEquiv n).symm_apply_apply w.2)
  right_inv p := by
    rcases p with ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩
    have hm := (blockGrayEquiv m).apply_symm_apply (p₁, q₁)
    have hn := (blockGrayEquiv n).apply_symm_apply (p₂, q₂)
    simp only [hm, hn]
  map_add' w₁ w₂ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    rfl
  map_smul' c w := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply]
    rfl

/-- Evaluation formula for `extendedGrayPairEquiv`. -/
@[simp]
theorem extendedGrayPairEquiv_apply {m n : ℕ} (w : (Fin m → F4v) × (Fin n → F4v)) :
    extendedGrayPairEquiv m n w =
      ((fun i ↦ (grayEquiv (w.1 i)).1, fun j ↦ (grayEquiv (w.2 j)).1),
        (fun i ↦ (grayEquiv (w.1 i)).2, fun j ↦ (grayEquiv (w.2 j)).2)) :=
  (rfl)

/-- Flattened extended Gray `F4`-linear isomorphism
`Φ : (Fin m → F4v) × (Fin n → F4v) ≃ₗ[F4] (Fin (2 * m + 2 * n) → F4)`. -/
noncomputable def extendedGrayVecEquiv (m n : ℕ) :
    ((Fin m → F4v) × (Fin n → F4v)) ≃ₗ[F4] (Fin (2 * m + 2 * n) → F4) :=
  ((((extendedGrayPairEquiv m n).trans
      ((doubleSumEquiv F4 m n).prodCongr (doubleSumEquiv F4 m n))).trans
    ((LinearEquiv.funCongrLeft F4 F4 finSumFinEquiv.symm).prodCongr
      (LinearEquiv.funCongrLeft F4 F4 finSumFinEquiv.symm))).trans
    (doubleSumEquiv F4 (m + n) (m + n))).trans
    (LinearEquiv.funCongrLeft F4 F4
      (finSumFinEquiv.trans (finCongr (by omega : (m + n) + (m + n) = 2 * m + 2 * n))).symm)

/-- Injectivity of the extended Gray map `extendedGrayVecEquiv m n`. -/
theorem extendedGrayVecEquiv_injective (m n : ℕ) :
    Function.Injective (extendedGrayVecEquiv m n) :=
  (extendedGrayVecEquiv m n).injective

/-! ### Zero/one counts, Hamming weight formula for GC weight, and Theorem 6.1 -/

/-- Number of zero coordinates in a vector `y : Fin N → F4`. -/
noncomputable def countZeroVec {N : ℕ} (y : Fin N → F4) : ℕ :=
  #{k : Fin N | y k = 0}

/-- Number of coordinates equal to `1` in a vector `y : Fin N → F4`. -/
noncomputable def countOneVec {N : ℕ} (y : Fin N → F4) : ℕ :=
  #{k : Fin N | y k = 1}

/-- Equation (4): the number of `0`s in `y : Fin N → F4` equals
`N - hammingNorm y`. -/
theorem countZeroVec_eq_sub_hammingNorm {N : ℕ} (y : Fin N → F4) :
    countZeroVec y = N - hammingNorm y := by
  classical
  have hpart : #{k : Fin N | y k = 0} + #{k : Fin N | y k ≠ 0} = N := by
    simpa [Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (fun k : Fin N ↦ y k = 0)
        (s := (Finset.univ : Finset (Fin N))))
  have hham : hammingNorm y = #{k : Fin N | y k ≠ 0} := rfl
  rw [countZeroVec, hham]
  omega

/-- Equation (5): the number of `1`s in `y : Fin N → F4` equals
`N - hammingNorm (y + 1)`. -/
theorem countOneVec_eq_sub_hammingNorm_add_one {N : ℕ} (y : Fin N → F4) :
    countOneVec y = N - hammingNorm (y + 1) := by
  have heq : countOneVec y = countZeroVec (y + 1) := by
    classical
    simp only [countOneVec, countZeroVec]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.one_apply]
    refine ⟨fun h ↦ by rw [h, CharTwo.add_self_eq_zero], fun h ↦ ?_⟩
    calc y k = (y k + 1) + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = 0 + 1 := by rw [h]
      _ = 1 := zero_add 1
  rw [heq, countZeroVec_eq_sub_hammingNorm]

private lemma gcWeightBase_f4ToDNABase_add_one (x : F4) :
    gcWeightBase (f4ToDNABase x) + 1 =
      (if x ≠ 0 then 1 else 0) + (if x + 1 ≠ 0 then 1 else 0) := by
  rcases eq_f4_cases x with rfl | rfl | rfl | rfl
  · simp
  · simp [CharTwo.add_self_eq_zero]
  · simp [gamma_ne_zero, gamma_add_one_ne_zero]
  · have h2 : (gamma + 1) + 1 ≠ 0 := by
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      exact gamma_ne_zero
    simp [gamma_add_one_ne_zero, h2]

private lemma gcWeightBase_f4ToDNABase_eq_indicator (x : F4) :
    gcWeightBase (f4ToDNABase x) = if ¬ (x = 0 ∨ x = 1) then 1 else 0 := by
  rcases eq_f4_cases x with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp [gamma_ne_zero, gamma_ne_one]
  · simp [gamma_add_one_ne_zero, gamma_ne_zero]

private lemma sum_flattenDNAPairs_gcWeight {k : ℕ} (w : Fin k → DNADoublePair) :
    (∑ i : Fin (2 * k), gcWeightBase (flattenDNAPairs k w i)) =
      (∑ j : Fin k, gcWeightBase (w j).1) + (∑ j : Fin k, gcWeightBase (w j).2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ← add_assoc,
      add_right_comm _ (gcWeightBase _), add_assoc _ (gcWeightBase _),
      ← ih (fun j : Fin k ↦ w j.castSucc)]
    have hsplit : (∑ i : Fin (2 * (k + 1)), gcWeightBase (flattenDNAPairs (k + 1) w i)) =
        (∑ i : Fin (2 * k), gcWeightBase (flattenDNAPairs (k + 1) w ⟨i.1, by omega⟩)) +
          gcWeightBase (flattenDNAPairs (k + 1) w ⟨2 * k, by omega⟩) +
          gcWeightBase (flattenDNAPairs (k + 1) w ⟨2 * k + 1, by omega⟩) := by
      change (∑ i : Fin ((2 * k + 1) + 1), gcWeightBase (flattenDNAPairs (k + 1) w i)) = _
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rfl
    rw [hsplit]
    have hpre : (∑ i : Fin (2 * k), gcWeightBase (flattenDNAPairs (k + 1) w ⟨i.1, by omega⟩)) =
        ∑ i : Fin (2 * k), gcWeightBase (flattenDNAPairs k (fun j : Fin k ↦ w j.castSucc) i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [flattenDNAPairs_apply, flattenDNAPairs_apply]
      split_ifs <;> rfl
    have heven : flattenDNAPairs (k + 1) w ⟨2 * k, by omega⟩ = (w (Fin.last k)).1 := by
      rw [flattenDNAPairs_apply]
      simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
      rfl
    have hodd : flattenDNAPairs (k + 1) w ⟨2 * k + 1, by omega⟩ = (w (Fin.last k)).2 := by
      rw [flattenDNAPairs_apply]
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [hdiv]
      rfl
    rw [hpre, heven, hodd]
    ring

private lemma doubleSumEquiv_apply {R : Type*} [Semiring R] (m n : ℕ)
    (w : (Fin m → R) × (Fin n → R)) (x : Fin m ⊕ Fin n) :
    doubleSumEquiv R m n w x = Sum.elim w.1 w.2 x := by
  rw [doubleSumEquiv_def]
  rfl

private lemma sum_extendedGrayVecEquiv {m n : ℕ} (f : F4 → ℕ)
    (w : (Fin m → F4v) × (Fin n → F4v)) :
    (∑ k : Fin (2 * m + 2 * n), f (extendedGrayVecEquiv m n w k)) =
      (∑ i : Fin m, f (grayEquiv (w.1 i)).1) + (∑ j : Fin n, f (grayEquiv (w.2 j)).1) +
        (∑ i : Fin m, f (grayEquiv (w.1 i)).2) + (∑ j : Fin n, f (grayEquiv (w.2 j)).2) := by
  let g : (Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n) → F4 :=
    Sum.elim
      (Sum.elim (fun i : Fin m ↦ (grayEquiv (w.1 i)).1) (fun j : Fin n ↦ (grayEquiv (w.2 j)).1))
      (Sum.elim (fun i : Fin m ↦ (grayEquiv (w.1 i)).2) (fun j : Fin n ↦ (grayEquiv (w.2 j)).2))
  let e : (Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n) ≃ Fin (2 * m + 2 * n) :=
    (finSumFinEquiv.sumCongr finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by omega : (m + n) + (m + n) = 2 * m + 2 * n)))
  have hcomp : ∀ k : Fin (2 * m + 2 * n), extendedGrayVecEquiv m n w k = g (e.symm k) := by
    intro k
    simp only [extendedGrayVecEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.funCongrLeft_apply, extendedGrayPairEquiv, blockGrayEquiv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, e, g,
      Equiv.symm_trans_apply, Equiv.sumCongr_symm, LinearMap.funLeft_apply, doubleSumEquiv_apply]
    rcases finSumFinEquiv.symm ((finCongr (by omega : (m + n) + (m + n) = 2 * m + 2 * n)).symm k)
      with i | j <;> rfl
  simp_rw [hcomp]
  rw [Equiv.sum_comp e.symm (fun x ↦ f (g x)), Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [g, Sum.elim_inl, Sum.elim_inr]
  ring

private lemma gcWeight_eq_sum_extendedGray {m n : ℕ} (ζ : (Fin m → F4v) × (Fin n → F4v)) :
    gcWeight ζ =
      ∑ k : Fin (2 * m + 2 * n), gcWeightBase (f4ToDNABase (extendedGrayVecEquiv m n ζ k)) := by
  rw [gcWeight_def, gcWeightDNA, thetaMap_def, gcContent_eq_sum_gcWeightBase,
    gcContent_eq_sum_gcWeightBase]
  change (∑ i : Fin (2 * m),
      gcWeightBase (flattenDNAPairs m (fun i ↦ psiEquiv (ζ.1 i)) i)) +
      (∑ j : Fin (2 * n),
        gcWeightBase (flattenDNAPairs n (fun j ↦ psiEquiv (ζ.2 j)) j)) = _
  rw [sum_flattenDNAPairs_gcWeight, sum_flattenDNAPairs_gcWeight,
    sum_extendedGrayVecEquiv (fun x ↦ gcWeightBase (f4ToDNABase x)) ζ]
  simp only [psiEquiv_apply]
  ring

/-- Equation (3): `W_{GC}(ζ)` equals `2m + 2n` minus the sum of the number of `0`s
and the number of `1`s in the extended Gray image `Φ(ζ)`. -/
theorem gcWeight_eq_sub_count_zero_one {m n : ℕ} (ζ : (Fin m → F4v) × (Fin n → F4v)) :
    gcWeight ζ =
      (2 * m + 2 * n) -
        (countZeroVec (extendedGrayVecEquiv m n ζ) +
          countOneVec (extendedGrayVecEquiv m n ζ)) := by
  classical
  have hsum :
      (∑ k : Fin (2 * m + 2 * n),
        (gcWeightBase (f4ToDNABase (extendedGrayVecEquiv m n ζ k)) +
          ((if extendedGrayVecEquiv m n ζ k = 0 then 1 else 0) +
            (if extendedGrayVecEquiv m n ζ k = 1 then 1 else 0)))) =
        ∑ _ : Fin (2 * m + 2 * n), (1 : ℕ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [gcWeightBase_f4ToDNABase_eq_indicator]
    rcases eq_f4_cases (extendedGrayVecEquiv m n ζ k) with h | h | h | h
    · simp [h]
    · simp [h, zero_ne_one.symm]
    · simp [h, gamma_ne_zero, gamma_ne_one]
    · simp [h, gamma_add_one_ne_zero, gamma_ne_zero]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, ← Finset.card_filter] at hsum
  rw [← gcWeight_eq_sum_extendedGray] at hsum
  change gcWeight ζ + (countZeroVec (extendedGrayVecEquiv m n ζ) +
    countOneVec (extendedGrayVecEquiv m n ζ)) = 2 * m + 2 * n at hsum
  omega

/-- Lower bound `2m + 2n ≤ W_H(Φ(ζ)) + W_H(Φ(ζ) + 1)` ensuring exact non-truncated subtraction
in the GC weight formula. -/
theorem two_mul_add_le_hammingNorm_add {m n : ℕ} (ζ : (Fin m → F4v) × (Fin n → F4v)) :
    2 * m + 2 * n ≤
      hammingNorm (extendedGrayVecEquiv m n ζ) +
        hammingNorm (extendedGrayVecEquiv m n ζ + 1) := by
  classical
  have hsum :
      (∑ k : Fin (2 * m + 2 * n),
        (gcWeightBase (f4ToDNABase (extendedGrayVecEquiv m n ζ k)) + 1)) =
        ∑ k : Fin (2 * m + 2 * n),
          ((if extendedGrayVecEquiv m n ζ k ≠ 0 then 1 else 0) +
            (if extendedGrayVecEquiv m n ζ k + 1 ≠ 0 then 1 else 0)) :=
    Finset.sum_congr rfl fun k _ ↦ gcWeightBase_f4ToDNABase_add_one _
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, ← Finset.card_filter] at hsum
  rw [← gcWeight_eq_sum_extendedGray] at hsum
  have hham1 : hammingNorm (extendedGrayVecEquiv m n ζ) =
      #{k : Fin (2 * m + 2 * n) | extendedGrayVecEquiv m n ζ k ≠ 0} := rfl
  have hham2 : hammingNorm (extendedGrayVecEquiv m n ζ + 1) =
      #{k : Fin (2 * m + 2 * n) | extendedGrayVecEquiv m n ζ k + 1 ≠ 0} := rfl
  rw [← hham1, ← hham2] at hsum
  omega

/-- **GC weight formula via the extended Gray map**: for every `ζ ∈ (Fin m → F4v) × (Fin n → F4v)`,
`W_{GC}(ζ) = W_H(Φ(ζ)) + W_H(Φ(ζ) + 1) - (2m + 2n)`. -/
theorem gcWeight_eq_hammingNorm_add_sub {m n : ℕ} (ζ : (Fin m → F4v) × (Fin n → F4v)) :
    gcWeight ζ =
      hammingNorm (extendedGrayVecEquiv m n ζ) +
        hammingNorm (extendedGrayVecEquiv m n ζ + 1) - (2 * m + 2 * n) := by
  rw [gcWeight_eq_sub_count_zero_one, countZeroVec_eq_sub_hammingNorm,
    countOneVec_eq_sub_hammingNorm_add_one]
  have hle1 : hammingNorm (extendedGrayVecEquiv m n ζ) ≤ 2 * m + 2 * n := by
    convert hammingNorm_le_card_fintype (x := extendedGrayVecEquiv m n ζ)
    exact (Fintype.card_fin _).symm
  have hle2 : hammingNorm (extendedGrayVecEquiv m n ζ + 1) ≤ 2 * m + 2 * n := by
    convert hammingNorm_le_card_fintype (x := extendedGrayVecEquiv m n ζ + 1)
    exact (Fintype.card_fin _).symm
  have hsum := two_mul_add_le_hammingNorm_add ζ
  omega

/-- The GC weight enumerator polynomial `W_{GC}(C) = ∑_{ζ ∈ C} x^{W_{GC}(ζ)}` of an `F4v`-double
linear code `C`. -/
@[expose] noncomputable def gcWeightEnumerator {m n : ℕ} (C : RDoubleLinearCode m n) : ℤ[X] :=
  ∑ ζ : C, (X : ℤ[X]) ^ gcWeight ζ.1

/-- Defining equation for `gcWeightEnumerator`. -/
theorem gcWeightEnumerator_def {m n : ℕ} (C : RDoubleLinearCode m n) :
    gcWeightEnumerator C = ∑ ζ : C, (X : ℤ[X]) ^ gcWeight ζ.1 := (rfl)

/-- **GC weight enumerator theorem**: for any `F4v`-double linear code `C` of
block lengths `(m, n)`,
`W_{GC}(C) = ∑_{y ∈ Φ(C)} x^{W_H(y) + W_H(y + 1) - (2m + 2n)}`. -/
theorem gcWeightEnumerator_eq_sum_extendedGray {m n : ℕ} (C : RDoubleLinearCode m n) :
    gcWeightEnumerator C =
      ∑ y ∈ Finset.univ.image (fun ζ : C ↦ extendedGrayVecEquiv m n ζ.1),
        (X : ℤ[X]) ^ (hammingNorm y + hammingNorm (y + 1) - (2 * m + 2 * n)) := by
  classical
  have hinj : Function.Injective (fun ζ : C ↦ extendedGrayVecEquiv m n ζ.1) :=
    fun ζ₁ ζ₂ h ↦ Subtype.ext ((extendedGrayVecEquiv_injective m n) h)
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), gcWeightEnumerator_def]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [gcWeight_eq_hammingNorm_add_sub]

private lemma extendedGrayVecEquiv_const_of_eq {m n : ℕ} {r : F4v} {a : F4}
    (h : grayEquiv r = (a, a)) :
    extendedGrayVecEquiv m n (fun _ ↦ r, fun _ ↦ r) = fun _ ↦ a := by
  ext k
  simp only [extendedGrayVecEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.funCongrLeft_apply, extendedGrayPairEquiv_apply, LinearMap.funLeft_apply,
    doubleSumEquiv_apply, Equiv.symm_trans_apply, h]
  rcases finSumFinEquiv.symm ((finCongr (by omega : (m + n) + (m + n) = 2 * m + 2 * n)).symm k)
    with p | q
  · simp only [Sum.elim_inl, LinearMap.funLeft_apply, doubleSumEquiv_apply]
    rcases finSumFinEquiv.symm p with i | j <;> rfl
  · simp only [Sum.elim_inr, LinearMap.funLeft_apply, doubleSumEquiv_apply]
    rcases finSumFinEquiv.symm q with i | j <;> rfl

private lemma allOnesDouble_eq (m n : ℕ) :
    allOnesDouble m n = (fun _ : Fin m ↦ (1 : F4v), fun _ : Fin n ↦ (1 : F4v)) := by
  have h0 : doubleComplement m n 0 = allOnesDouble m n := by
    simpa using doubleComplement_add_self m n 0
  have htheta : thetaMap m n (allOnesDouble m n) =
      thetaMap m n (fun _ : Fin m ↦ (1 : F4v), fun _ : Fin n ↦ (1 : F4v)) := by
    rw [← h0, thetaMap_doubleComplement]
    have hA : psiEquiv 0 = (.A, .A) := psiEquiv_table.1
    have hT : psiEquiv 1 = (.T, .T) := psiEquiv_table.2.1
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · rw [thetaMap_def, thetaMap_def, dnaComplement_apply]
      change InformationTheory.Coding.dnaCompl
          (flattenDNAPairs m (fun _ ↦ psiEquiv (0 : F4v))) i =
        flattenDNAPairs m (fun _ ↦ psiEquiv (1 : F4v)) i
      simp only [InformationTheory.Coding.dnaCompl_apply, flattenDNAPairs_apply, hA, hT]
      split_ifs <;> simp only [wccBase_A]
    · rw [thetaMap_def, thetaMap_def, dnaComplement_apply]
      change InformationTheory.Coding.dnaCompl
          (flattenDNAPairs n (fun _ ↦ psiEquiv (0 : F4v))) j =
        flattenDNAPairs n (fun _ ↦ psiEquiv (1 : F4v)) j
      simp only [InformationTheory.Coding.dnaCompl_apply, flattenDNAPairs_apply, hA, hT]
      split_ifs <;> simp only [wccBase_A]
  exact thetaMap_injective m n htheta

/-- **Non-degenerate GC weight witness on a length-`(2, 2)` reversible-complement DNA code**:
taking `C₁ = ⟨(X + 1 | 0), (γ + 1 | 1)⟩` over `F4` and `C = (1 + v) C₁ ⊕ v C₁`, `C` is a
nontrivial, proper reversible-complement `F4v`-double cyclic code containing both
`allOnesDouble 2 2` (with `gcWeight = 0`) and `ζ = (γ, γ | γ, γ)` (with `gcWeight ζ = 8`,
`hammingNorm (Φ(ζ)) = 8`, and `hammingNorm (Φ(ζ) + 1) = 8`, illustrating `8 = 8 + 8 - 8`). -/
theorem example_gcWeight_nondegenerate :
    let C₁ : F4DoubleLinearCode 2 2 := f4DoubleCyclicCodeOfPolys 2 2 (X + 1) (C (gamma + 1)) 1
    let C : RDoubleLinearCode 2 2 := idempotentCombine C₁ C₁
    let ζ : (Fin 2 → F4v) × (Fin 2 → F4v) := (fun _ ↦ gammaV, fun _ ↦ gammaV)
    IsRDoubleCyclicCode C ∧
      IsReversibleComplementRDoubleCode C ∧
      C ≠ ⊥ ∧
      C ≠ ⊤ ∧
      allOnesDouble 2 2 ∈ C ∧
      gcWeight (allOnesDouble 2 2) = 0 ∧
      ζ ∈ C ∧
      gcWeight ζ = 8 ∧
      hammingNorm (extendedGrayVecEquiv 2 2 ζ) = 8 ∧
      hammingNorm (extendedGrayVecEquiv 2 2 ζ + 1) = 8 := by
  intro C₁ C ζ
  have hex := example_reversibleComplement_rDoubleCyclic_two_two
  dsimp only at hex
  obtain ⟨hcyc, hrc, _, _, hall, _, hne_bot, hne_top⟩ := hex
  have hgray1 : extendedGrayVecEquiv 2 2 (allOnesDouble 2 2) = fun _ ↦ 1 := by
    rw [allOnesDouble_eq]
    exact extendedGrayVecEquiv_const_of_eq (map_one grayEquiv)
  have hgc1 : gcWeight (allOnesDouble 2 2) = 0 := by
    rw [gcWeight_eq_sum_extendedGray, hgray1]
    simp only [f4ToDNABase_one, gcWeightBase_T, Finset.sum_const_zero]
  have hζ_eq : ζ = gammaV • allOnesDouble 2 2 := by
    rw [allOnesDouble_eq]
    exact Prod.ext (funext fun _ ↦ (mul_one _).symm) (funext fun _ ↦ (mul_one _).symm)
  have hζ_mem : ζ ∈ C := hζ_eq ▸ C.smul_mem gammaV hall
  have hgg : grayEquiv gammaV = (gamma, gamma) := by
    rw [← mkF4v_gamma_zero, grayEquiv_mkF4v, add_zero]
  have hgray_ζ : extendedGrayVecEquiv 2 2 ζ = fun _ ↦ gamma :=
    extendedGrayVecEquiv_const_of_eq hgg
  have hnorm1 : hammingNorm (extendedGrayVecEquiv 2 2 ζ) = 8 := by
    rw [hgray_ζ]
    change hammingNorm (Function.const (Fin (2 * 2 + 2 * 2)) gamma) = 8
    simp only [TauCeti.hammingNorm_const, gamma_ne_zero, ↓reduceIte, Fintype.card_fin]
  have hnorm2 : hammingNorm (extendedGrayVecEquiv 2 2 ζ + 1) = 8 := by
    rw [hgray_ζ]
    change hammingNorm (Function.const (Fin (2 * 2 + 2 * 2)) (gamma + 1)) = 8
    simp only [TauCeti.hammingNorm_const, gamma_add_one_ne_zero, ↓reduceIte, Fintype.card_fin]
  have hgc_ζ : gcWeight ζ = 8 := by
    rw [gcWeight_eq_hammingNorm_add_sub, hnorm1, hnorm2]
  exact ⟨hcyc, hrc, hne_bot, hne_top, hall, hgc1, hζ_mem, hgc_ζ, hnorm1, hnorm2⟩

end Papers.arxiv_2512_13295
