module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas, Sadok
   Kallel, "Constrained polynomial roots and a modulated approach to Schur stability",
   arXiv:2503.11252, https://arxiv.org/abs/2503.11252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.Polynomial.SymmetricPower
public import Papers.arxiv_2503_11252.Defs

import TauCeti.Data.Sym.Basic
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# The Algebraic Theory of Constrained Polynomial Roots (`arXiv:2503.11252`, Section 2)

Formalization of the general algebraic root-locus and coefficient-locus theory from Section 2 of
Ziyad AlSharawi, Jose S. Cánovas, and Sadok Kallel, *"Constrained
polynomial roots and a modulated approach to Schur stability"* (`arXiv:2503.11252v1`,
`RevisedV4.tex` lines 170–273), proved under standard Lean axioms:

1. **Signed elementary symmetric polynomials and the symmetric-power chart**:
   `signedEsymm`, permutation invariance `signedEsymm_comp_perm`, specializations `signedEsymm_one`
   and `signedEsymm_self`, compatibility with `Sym.coeffEquiv` and `Sym.coeffHomeomorph`, and
   the commuting-diagram image identity
   `image_coeffEquiv_comp_ofFn_realRootLocus` relating `realRootLocus n B` and `coeffLocus n B`.
2. **Conjugate-involution strata and semialgebraicity of the real-polynomial root locus**:
   `conjInvolutionStratum`, decomposition of real-coefficient root tuples as
   the finite union over involutive permutations
   `setOf_coeff_prod_im_eq_zero_eq_iUnion_conjInvolutionStratum`, and
   `isComplexTupleSemialgebraic_realRootLocus`.
3. **Semialgebraicity of the coefficient locus**:
   `isSemialgebraic_coeffLocus` and its positive-degree specialization
   `isSemialgebraic_coeffLocus_of_one_le` via real-part multivariate polynomial maps and
   Tarski–Seidenberg polynomial-image closure (`TauCeti.IsSemialgebraic.image_eval`).

## Main declarations

- `Papers.arxiv_2503_11252.signedEsymm`,
  `Papers.arxiv_2503_11252.coeffEquiv_ofFn_eq_signedEsymm`,
  `Papers.arxiv_2503_11252.coeffHomeomorph_ofFn_eq_signedEsymm`,
  `Papers.arxiv_2503_11252.image_coeffEquiv_comp_ofFn_realRootLocus`
- `Papers.arxiv_2503_11252.conjInvolutionStratum`,
  `Papers.arxiv_2503_11252.setOf_coeff_prod_im_eq_zero_eq_iUnion_conjInvolutionStratum`,
  `Papers.arxiv_2503_11252.isComplexTupleSemialgebraic_conjInvolutionStratum`,
  `Papers.arxiv_2503_11252.isComplexTupleSemialgebraic_realRootLocus`
- `Papers.arxiv_2503_11252.isSemialgebraic_coeffLocus`,
  `Papers.arxiv_2503_11252.isSemialgebraic_coeffLocus_of_one_le`

## Source correspondence

Corresponds to `RevisedV4.tex` (`arXiv:2503.11252v1`), Section 2
(`\label{algebraictheory}`, lines 170–273):

- Lines 185–189 & 262–273: `isSemialgebraic_coeffLocus`,
  `isSemialgebraic_coeffLocus_of_one_le`, `image_coeffEquiv_comp_ofFn_realRootLocus`.
- Lines 213–234 (`\eqref{mappsi}`): `signedEsymm`, `signedEsymm_comp_perm`, `signedEsymm_one`,
  `signedEsymm_self`, `coeffEquiv_ofFn_eq_signedEsymm`, `coeffHomeomorph_ofFn_eq_signedEsymm`.
- Lines 236–260 (`\eqref{mlstratum}`): `conjInvolutionStratum`,
  `setOf_coeff_prod_im_eq_zero_eq_iUnion_conjInvolutionStratum`,
  `isComplexTupleSemialgebraic_conjInvolutionStratum`,
  `isComplexTupleSemialgebraic_realRootLocus`.
-/

public section

namespace Papers.arxiv_2503_11252

/-! ### 1. Signed Elementary Symmetric Polynomials and the Symmetric-Power Chart -/

/-- The $k$-th signed elementary symmetric function
$e_k(z_0, \dots, z_{n-1}) = (-1)^k \sum_{i_1 < \dots < i_k} z_{i_1} \cdots z_{i_k}$ of an ordered
complex $n$-tuple $z : \mathrm{Fin}\,n \to \mathbb{C}$. -/
noncomputable def signedEsymm {n : ℕ} (k : ℕ) (z : Fin n → ℂ) : ℂ :=
  (-1) ^ k * (Sym.ofFn z : Multiset ℂ).esymm k

theorem signedEsymm_def {n : ℕ} (k : ℕ) :
    signedEsymm (n := n) k = fun z ↦ (-1) ^ k * (Sym.ofFn z : Multiset ℂ).esymm k := by rfl

@[simp, grind =] theorem signedEsymm_apply {n : ℕ} (k : ℕ) (z : Fin n → ℂ) :
    signedEsymm k z = (-1) ^ k * (Sym.ofFn z : Multiset ℂ).esymm k := by rfl

/-- Permutation invariance of the signed elementary symmetric functions under
`Equiv.Perm (Fin n)`. -/
theorem signedEsymm_comp_perm {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ) :
    signedEsymm k (z ∘ σ) = signedEsymm k z := by
  simp only [signedEsymm_apply, Sym.ofFn_comp_perm]

/-- The first signed elementary symmetric function equals $-\sum_i z_i$. -/
theorem signedEsymm_one {n : ℕ} (z : Fin n → ℂ) :
    signedEsymm 1 z = -∑ i : Fin n, z i := by
  rw [signedEsymm_apply, pow_one, neg_one_mul, Multiset.esymm_one, Sym.coe_ofFn,
    Multiset.sum_coe, List.sum_ofFn]

/-- The $n$-th signed elementary symmetric function on $n$ variables equals
$(-1)^n \prod_i z_i$. -/
theorem signedEsymm_self {n : ℕ} (z : Fin n → ℂ) :
    signedEsymm n z = (-1) ^ n * ∏ i : Fin n, z i := by
  have h0 := Sym.coeff_toMonic (Sym.ofFn z) (Nat.zero_le n)
  rw [Nat.sub_zero, Sym.coeff_zero_toMonic] at h0
  rw [signedEsymm_apply, ← h0, Sym.coe_ofFn, Multiset.prod_coe, List.prod_ofFn]

/-- Compatibility between the algebraic symmetric-power chart `Sym.coeffEquiv ℂ n` composed with
the quotient map `Sym.ofFn` and the signed elementary symmetric functions. -/
theorem coeffEquiv_ofFn_eq_signedEsymm {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    Sym.coeffEquiv ℂ n (Sym.ofFn z) i = signedEsymm (n - i.1) z := by
  rw [Sym.coeffEquiv_apply, signedEsymm_apply]

/-- Compatibility between the topological homeomorphism `Sym.coeffHomeomorph ℂ n` composed with
`Sym.ofFn` and the signed elementary symmetric functions. -/
theorem coeffHomeomorph_ofFn_eq_signedEsymm {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    Sym.coeffHomeomorph ℂ n (Sym.ofFn z) i = signedEsymm (n - i.1) z := by
  rw [Sym.coeffHomeomorph_apply, coeffEquiv_ofFn_eq_signedEsymm]

private lemma aeval_monicOfCoeff_eq_eval {n : ℕ} (a : Fin n → ℝ) (w : ℂ) :
    Polynomial.aeval w (TauCeti.Polynomial.monicOfCoeff a) =
      (TauCeti.Polynomial.monicOfCoeff (fun i : Fin n ↦ (a i : ℂ))).eval w := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, TauCeti.Polynomial.map_monicOfCoeff]
  rfl

/-- Commuting-diagram identity: the image of the real-polynomial root locus `realRootLocus n B`
under `Sym.coeffEquiv ℂ n ∘ Sym.ofFn` coincides with the real-part subspace embedding of the
coefficient locus `coeffLocus n B` into $\mathbb{C}^n$. -/
theorem image_coeffEquiv_comp_ofFn_realRootLocus (n : ℕ) (B : Set ℂ) :
    (Sym.coeffEquiv ℂ n ∘ Sym.ofFn) '' realRootLocus n B =
      (fun (a : Fin n → ℝ) (i : Fin n) ↦ (a i : ℂ)) '' coeffLocus n B := by
  ext c
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases mem_realRootLocus_iff.mp hz with ⟨hzB, hzim⟩
    let a : Fin n → ℝ := fun k ↦ (Sym.coeffEquiv ℂ n (Sym.ofFn z) k).re
    have ha_coe : (fun k : Fin n ↦ (a k : ℂ)) = Sym.coeffEquiv ℂ n (Sym.ofFn z) := by
      ext k
      apply Complex.ext
      · simp [a]
      · rw [Complex.ofReal_im, Sym.coeffEquiv_ofFn_apply]
        exact (hzim k).symm
    refine ⟨a, mem_coeffLocus_iff.mpr fun w hw ↦ ?_, ha_coe⟩
    rw [aeval_monicOfCoeff_eq_eval, ha_coe, ← Sym.toMonic_coeffEquiv_symm,
      Equiv.symm_apply_apply, Sym.toMonic_ofFn, Polynomial.eval_prod] at hw
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hw
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    exact hi ▸ hzB i
  · rintro ⟨a, ha, rfl⟩
    let s : Sym ℂ n := (Sym.coeffEquiv ℂ n).symm (fun i ↦ (a i : ℂ))
    obtain ⟨z, hz⟩ := Sym.ofFn_surjective s
    refine ⟨z, mem_realRootLocus_iff.mpr ⟨fun i ↦ ?_, fun k ↦ ?_⟩, ?_⟩
    · have hmem : z i ∈ (s : Multiset ℂ) := by
        rw [← hz, Sym.mem_coe]; exact Sym.mem_ofFn.mpr ⟨i, rfl⟩
      have hroot : (Sym.toMonic s : Polynomial ℂ).IsRoot (z i) := Sym.mem_iff_isRoot.mp hmem
      rw [Polynomial.IsRoot.def, Sym.toMonic_coeffEquiv_symm,
        ← aeval_monicOfCoeff_eq_eval] at hroot
      exact mem_coeffLocus_iff.mp ha (z i) hroot
    · have hcoeff : (∏ j : Fin n, (Polynomial.X - Polynomial.C (z j))).coeff k.1 = (a k : ℂ) := by
        rw [← Sym.coeffEquiv_ofFn_apply, hz, Equiv.apply_symm_apply]
      rw [hcoeff, Complex.ofReal_im]
    · simp only [Function.comp_apply, hz, s, Equiv.apply_symm_apply]

/-! ### 2. Conjugate-Involution Strata and Semialgebraicity of the Root Locus -/

/-- The conjugate-partition stratum $\mathcal{Z}_n^\sigma \subseteq \mathbb{C}^n$ associated with a
permutation $\sigma \in \mathfrak{S}_n$: when $\sigma$ is an involution, fixed points $\sigma(i)=i$
impose $z_i = \bar{z}_i$ ($\mathrm{Im}(z_i) = 0$) and $2$-cycles $\sigma(r)=s$ impose
$z_r = \bar{z}_s$. -/
def conjInvolutionStratum {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℂ) :=
  {z | ∀ i, z i = star (z (σ i))}

theorem conjInvolutionStratum_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    conjInvolutionStratum σ = {z | ∀ i, z i = star (z (σ i))} := by rfl

@[simp, grind =] theorem mem_conjInvolutionStratum_iff {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {z : Fin n → ℂ} :
    z ∈ conjInvolutionStratum σ ↔ ∀ i, z i = star (z (σ i)) := by rfl

private lemma apply_swap_of_eq {α β : Type*} [DecidableEq α] {f : α → β} {u v : α}
    (huv : f u = f v) (x : α) :
    f (Equiv.swap u v x) = f x := by
  by_cases hxu : x = u
  · rw [hxu, Equiv.swap_apply_left, huv]
  · by_cases hxv : x = v
    · rw [hxv, Equiv.swap_apply_right, huv]
    · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]

private lemma exists_involutive_of_perm {n : ℕ} (z : Fin n → ℂ) :
    ∀ (m : ℕ) (U : Finset (Fin n)) (π : Equiv.Perm (Fin n)), U.card = m →
      (∀ i ∉ U, π i = i) → (∀ i ∈ U, z i = star (z (π i))) →
      ∃ σ : Equiv.Perm (Fin n),
        Function.Involutive σ ∧ (∀ i ∉ U, σ i = i) ∧ ∀ i ∈ U, z i = star (z (σ i)) := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro U π hcard hfix hconj
    have hmaps : ∀ x ∈ U, π x ∈ U := fun x hx ↦ by
      by_contra hnot
      have hpx : π x = x := π.injective (hfix (π x) hnot)
      exact hnot (hpx.symm ▸ hx)
    rcases U.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨Equiv.refl (Fin n), fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ h ↦ absurd h (by simp)⟩
    · let b : Fin n := π a
      have hb : b ∈ U := hmaps a ha
      have hzab : z a = star (z b) := hconj a ha
      by_cases hza : z a = star (z a)
      · have hba : z a = z b := star_injective (hza.symm.trans hzab)
        let U' : Finset (Fin n) := U.erase a
        let π' : Equiv.Perm (Fin n) := π.trans (Equiv.swap a b)
        have hlt : U'.card < m := hcard ▸ Finset.card_erase_lt_of_mem ha
        have hfix' : ∀ i ∉ U', π' i = i := fun i hi ↦ by
          by_cases hia : i = a
          · rw [hia]; simp [π', b]
          · have hiU : i ∉ U := fun h ↦ hi (Finset.mem_erase.mpr ⟨hia, h⟩)
            have hib : i ≠ b := fun h ↦ hiU (h ▸ hb)
            simp [π', hfix i hiU, Equiv.swap_apply_of_ne_of_ne hia hib]
        have hconj' : ∀ i ∈ U', z i = star (z (π' i)) := fun i hi ↦ by
          simp only [π', Equiv.trans_apply, apply_swap_of_eq hba]
          exact hconj i (Finset.mem_of_mem_erase hi)
        obtain ⟨σ, hinv, hσfix, hσconj⟩ := ih U'.card hlt U' π' rfl hfix' hconj'
        refine ⟨σ, hinv, fun i hi ↦ hσfix i (fun h ↦ hi (Finset.mem_of_mem_erase h)), ?_⟩
        intro i hi
        by_cases hia : i = a
        · rw [hia, hσfix a (Finset.notMem_erase a U)]; exact hza
        · exact hσconj i (Finset.mem_erase.mpr ⟨hia, hi⟩)
      · have hab : a ≠ b := fun h ↦ hza (h ▸ hzab)
        let c : Fin n := π b
        have hc : c ∈ U := hmaps b hb
        have hzac : z a = z c := by rw [hzab, hconj b hb, star_star]
        have hbc : b ≠ c := fun h ↦ hza (hzab.trans (by rw [h, ← hzac]))
        let π₁ : Equiv.Perm (Fin n) := π.trans (Equiv.swap a c)
        have hπ₁a : π₁ a = b := by simp [π₁, b, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
        have hπ₁b : π₁ b = a := by simp [π₁, c]
        let U' : Finset (Fin n) := (U.erase a).erase b
        let π' : Equiv.Perm (Fin n) := π₁.trans (Equiv.swap a b)
        have hb_er : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
        have hlt : U'.card < m := hcard ▸
          lt_trans (Finset.card_erase_lt_of_mem hb_er) (Finset.card_erase_lt_of_mem ha)
        have hπ'_other : ∀ i : Fin n, i ≠ a → i ≠ b → π' i = π₁ i := fun i hia hib ↦ by
          have h1 : π₁ i ≠ a := fun h ↦ hib (π₁.injective (h.trans hπ₁b.symm))
          have h2 : π₁ i ≠ b := fun h ↦ hia (π₁.injective (h.trans hπ₁a.symm))
          simp [π', Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hfix' : ∀ i ∉ U', π' i = i := fun i hi ↦ by
          by_cases hia : i = a
          · rw [hia]; simp [π', hπ₁a]
          · by_cases hib : i = b
            · rw [hib]; simp [π', hπ₁b]
            · have hiU : i ∉ U := fun h ↦
                hi (Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, h⟩⟩)
              have hic : i ≠ c := fun h ↦ hiU (h ▸ hc)
              rw [hπ'_other i hia hib]
              simp [π₁, hfix i hiU, Equiv.swap_apply_of_ne_of_ne hia hic]
        have hconj' : ∀ i ∈ U', z i = star (z (π' i)) := fun i hi ↦ by
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have hiU : i ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
          rw [hπ'_other i hia hib]
          simp only [π₁, Equiv.trans_apply, apply_swap_of_eq hzac]
          exact hconj i hiU
        obtain ⟨σ', hinv', hσ'fix, hσ'conj⟩ := ih U'.card hlt U' π' rfl hfix' hconj'
        have hσ'a : σ' a = a := hσ'fix a (by simp [U'])
        have hσ'b : σ' b = b := hσ'fix b (Finset.notMem_erase b _)
        let σ : Equiv.Perm (Fin n) := σ'.trans (Equiv.swap a b)
        have hσ_other : ∀ x : Fin n, x ≠ a → x ≠ b → σ x = σ' x := fun x hxa hxb ↦ by
          have h1 : σ' x ≠ a := fun h ↦ hxa (σ'.injective (h.trans hσ'a.symm))
          have h2 : σ' x ≠ b := fun h ↦ hxb (σ'.injective (h.trans hσ'b.symm))
          simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2]
        refine ⟨σ, fun x ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · by_cases hxa : x = a
          · rw [hxa]; simp [σ, hσ'a, hσ'b]
          · by_cases hxb : x = b
            · rw [hxb]; simp [σ, hσ'a, hσ'b]
            · have h1 : σ' x ≠ a := fun h ↦ hxa (σ'.injective (h.trans hσ'a.symm))
              have h2 : σ' x ≠ b := fun h ↦ hxb (σ'.injective (h.trans hσ'b.symm))
              rw [hσ_other x hxa hxb, hσ_other (σ' x) h1 h2, hinv' x]
        · have hia : i ≠ a := fun h ↦ hi (h ▸ ha)
          have hib : i ≠ b := fun h ↦ hi (h ▸ hb)
          rw [hσ_other i hia hib]
          exact hσ'fix i (fun h ↦ hi (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
        · by_cases hia : i = a
          · rw [hia]; simp [σ, hσ'a, hzab]
          · by_cases hib : i = b
            · rw [hib]; simp [σ, hσ'b, hzab]
            · rw [hσ_other i hia hib]
              exact hσ'conj i (Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, hi⟩⟩)

/-- Complex tuples whose monic linear-factor product has real coefficients decompose as the union
of the conjugate-involution strata `conjInvolutionStratum σ` over all involutions
`σ : Equiv.Perm (Fin n)`. -/
theorem setOf_coeff_prod_im_eq_zero_eq_iUnion_conjInvolutionStratum (n : ℕ) :
    {z : Fin n → ℂ | ∀ k : Fin n,
      ((∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))).coeff k.1).im = 0} =
    ⋃ (σ : {σ : Equiv.Perm (Fin n) // Function.Involutive σ}), conjInvolutionStratum σ.1 := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_conjInvolutionStratum_iff]
  constructor
  · intro hz
    have hcoeff_eq : Sym.coeffEquiv ℂ n (Sym.ofFn (fun i ↦ star (z i))) =
        Sym.coeffEquiv ℂ n (Sym.ofFn z) := by
      ext k
      rw [Sym.coeffEquiv_ofFn_apply, Sym.coeffEquiv_ofFn_apply]
      have hmap : (∏ i : Fin n, (Polynomial.X - Polynomial.C (star (z i)))) =
          (∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))).map (starRingEnd ℂ) := by
        simp [Polynomial.map_prod]
      rw [hmap, Polynomial.coeff_map]
      exact Complex.conj_eq_iff_im.mpr (hz k)
    obtain ⟨π, hπ⟩ := Sym.ofFn_eq_ofFn_iff.mp ((Sym.coeffEquiv ℂ n).injective hcoeff_eq)
    have hconj : ∀ i ∈ (Finset.univ : Finset (Fin n)), z i = star (z (π i)) := fun i _ ↦ by
      have hi := congrFun hπ.symm i
      exact hi
    obtain ⟨σ, hinv, -, hσ⟩ := exists_involutive_of_perm z _ Finset.univ π rfl
      (fun _ h ↦ absurd (Finset.mem_univ _) h) hconj
    exact ⟨⟨σ, hinv⟩, fun i ↦ hσ i (Finset.mem_univ i)⟩
  · rintro ⟨⟨σ, _⟩, hσ⟩ k
    have hprod_conj :
        (∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))).map (starRingEnd ℂ) =
          ∏ i : Fin n, (Polynomial.X - Polynomial.C (z i)) := by
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      symm
      calc
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))
          = ∏ i : Fin n, (Polynomial.X - Polynomial.C ((starRingEnd ℂ) (z (σ i)))) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← Complex.star_def, ← hσ i]
        _ = ∏ i : Fin n, (Polynomial.X - Polynomial.C ((starRingEnd ℂ) (z i))) :=
              Equiv.prod_comp σ fun i ↦ Polynomial.X - Polynomial.C ((starRingEnd ℂ) (z i))
    have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff k.1) hprod_conj
    rw [Polynomial.coeff_map] at hcoeff
    exact Complex.conj_eq_iff_im.mp hcoeff

/-- Each conjugate-involution stratum `conjInvolutionStratum σ` is a semialgebraic subset of
$\mathbb{C}^n$. -/
theorem isComplexTupleSemialgebraic_conjInvolutionStratum {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsComplexTupleSemialgebraic (conjInvolutionStratum σ) := by
  rw [isComplexTupleSemialgebraic_iff]
  have heq : (TauCeti.complexToRealPi (Fin n)).symm ⁻¹' conjInvolutionStratum σ =
      ⋂ i : Fin n,
        ({w : Fin n ⊕ Fin n → ℝ |
            MvPolynomial.eval w (MvPolynomial.X (Sum.inl i)) =
              MvPolynomial.eval w (MvPolynomial.X (Sum.inl (σ i)))} ∩
          {w : Fin n ⊕ Fin n → ℝ |
            MvPolynomial.eval w (MvPolynomial.X (Sum.inr i)) =
              MvPolynomial.eval w (-MvPolynomial.X (Sum.inr (σ i)))}) := by
    ext w
    simp only [Set.mem_preimage, mem_conjInvolutionStratum_iff, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_ofPred_eq, MvPolynomial.eval_X, map_neg]
    refine forall_congr' fun i ↦ ?_
    rw [Complex.ext_iff]
    simp [TauCeti.complexToRealPi_symm_apply]
  rw [heq]
  exact TauCeti.IsSemialgebraic.iInter fun i ↦
    (TauCeti.isSemialgebraic_eval_eq _ _).inter (TauCeti.isSemialgebraic_eval_eq _ _)

/-- If $B \subseteq \mathbb{C}$ is semialgebraic, then the ordered real-polynomial root locus
`realRootLocus n B` is a semialgebraic subset of $\mathbb{C}^n$. -/
theorem isComplexTupleSemialgebraic_realRootLocus (n : ℕ) {B : Set ℂ}
    (hB : IsComplexSemialgebraic B) :
    IsComplexTupleSemialgebraic (realRootLocus n B) := by
  have hprod : IsComplexTupleSemialgebraic {z : Fin n → ℂ | ∀ i : Fin n, z i ∈ B} := by
    rw [isComplexTupleSemialgebraic_iff]
    let proj : Fin n → Fin 2 → Fin n ⊕ Fin n :=
      fun i j ↦ if j = 0 then Sum.inl i else Sum.inr i
    have heq : (TauCeti.complexToRealPi (Fin n)).symm ⁻¹' {z : Fin n → ℂ | ∀ i : Fin n, z i ∈ B} =
        ⋂ i : Fin n,
          (fun w : Fin n ⊕ Fin n → ℝ ↦ w ∘ proj i) ⁻¹' (complexCoordEquiv ⁻¹' B) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun i ↦ ?_
      have hcoord : complexCoordEquiv (w ∘ proj i) =
          (TauCeti.complexToRealPi (Fin n)).symm w i := by
        simp [complexCoordEquiv_apply, TauCeti.complexToRealPi_symm_apply, proj]
      rw [hcoord]
    rw [heq]
    exact TauCeti.IsSemialgebraic.iInter fun i ↦
      (isComplexSemialgebraic_iff.mp hB).preimage_comp (proj i)
  have hreal : IsComplexTupleSemialgebraic
      {z : Fin n → ℂ | ∀ k : Fin n,
        ((∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))).coeff k.1).im = 0} := by
    rw [setOf_coeff_prod_im_eq_zero_eq_iUnion_conjInvolutionStratum,
      isComplexTupleSemialgebraic_iff, Set.preimage_iUnion]
    exact TauCeti.IsSemialgebraic.iUnion fun σ ↦
      isComplexTupleSemialgebraic_iff.mp (isComplexTupleSemialgebraic_conjInvolutionStratum σ.1)
  have hinter : realRootLocus n B =
      {z : Fin n → ℂ | ∀ i : Fin n, z i ∈ B} ∩
        {z : Fin n → ℂ | ∀ k : Fin n,
          ((∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))).coeff k.1).im = 0} := by
    ext z
    simp [mem_realRootLocus_iff, Set.mem_ofPred_eq]
  rw [isComplexTupleSemialgebraic_iff, hinter, Set.preimage_inter]
  exact (isComplexTupleSemialgebraic_iff.mp hprod).inter
    (isComplexTupleSemialgebraic_iff.mp hreal)

/-! ### 3. Semialgebraicity of the Coefficient Locus -/

private noncomputable def reMvPoly {σ : Type*} (q : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ q.support, MvPolynomial.monomial d (q.coeff d).re

private lemma eval_reMvPoly {σ : Type*} (q : MvPolynomial σ ℂ) (w : σ → ℝ) :
    MvPolynomial.eval w (reMvPoly q) =
      (MvPolynomial.eval (fun u : σ ↦ (w u : ℂ)) q).re := by
  rw [reMvPoly, map_sum, MvPolynomial.eval_eq]
  have hre : (∑ d ∈ q.support, q.coeff d * ∏ u ∈ d.support, (w u : ℂ) ^ d u).re =
      ∑ d ∈ q.support, (q.coeff d * ∏ u ∈ d.support, (w u : ℂ) ^ d u).re :=
    map_sum Complex.reAddGroupHom _ _
  rw [hre]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.eval_monomial]
  have hprod : (∏ u ∈ d.support, (w u : ℂ) ^ d u) =
      ((∏ u ∈ d.support, w u ^ d u : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hprod]
  simp only [Finsupp.prod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]

private noncomputable def coeffRealMvPoly (n : ℕ) (k : Fin n) :
    MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  reMvPoly ((∏ i : Fin n,
    (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inl i) +
      MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr i)))).coeff k.1)

private lemma eval_coeffRealMvPoly (n : ℕ) (w : Fin n ⊕ Fin n → ℝ) (k : Fin n) :
    MvPolynomial.eval w (coeffRealMvPoly n k) =
      ((∏ i : Fin n, (Polynomial.X -
        Polynomial.C ((TauCeti.complexToRealPi (Fin n)).symm w i))).coeff k.1).re := by
  rw [coeffRealMvPoly, eval_reMvPoly]
  let φ : MvPolynomial (Fin n ⊕ Fin n) ℂ →+* ℂ :=
    MvPolynomial.eval (fun u : Fin n ⊕ Fin n ↦ (w u : ℂ))
  have hpoly : Polynomial.map φ (∏ i : Fin n,
      (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inl i) +
        MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr i)))) =
      ∏ i : Fin n,
        (Polynomial.X - Polynomial.C ((TauCeti.complexToRealPi (Fin n)).symm w i)) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 1
    apply congrArg Polynomial.C
    simp only [φ, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      TauCeti.complexToRealPi_symm_apply]
    ring
  have hmap := congrArg (fun p : Polynomial ℂ ↦ (p.coeff k.1).re) hpoly
  rwa [Polynomial.coeff_map] at hmap

/-- For every semialgebraic subset $B \subseteq \mathbb{C}$, the coefficient locus
`coeffLocus n B` of degree-$n$ monic real polynomials with all complex roots in $B$ is a
semialgebraic subset of $\mathbb{R}^n$. -/
theorem isSemialgebraic_coeffLocus (n : ℕ) {B : Set ℂ} (hB : IsComplexSemialgebraic B) :
    TauCeti.IsSemialgebraic (coeffLocus n B) := by
  let R_real : Set (Fin n ⊕ Fin n → ℝ) :=
    (TauCeti.complexToRealPi (Fin n)).symm ⁻¹' realRootLocus n B
  have hR : TauCeti.IsSemialgebraic R_real :=
    isComplexTupleSemialgebraic_iff.mp (isComplexTupleSemialgebraic_realRootLocus n hB)
  have himg : coeffLocus n B =
      (fun (w : Fin n ⊕ Fin n → ℝ) (k : Fin n) ↦
        MvPolynomial.eval w (coeffRealMvPoly n k)) '' R_real := by
    have hcomm := image_coeffEquiv_comp_ofFn_realRootLocus n B
    ext a
    constructor
    · intro ha
      have hc : (fun k : Fin n ↦ (a k : ℂ)) ∈
          (Sym.coeffEquiv ℂ n ∘ Sym.ofFn) '' realRootLocus n B := by
        rw [hcomm]; exact ⟨a, ha, rfl⟩
      rcases hc with ⟨z, hz, hzc⟩
      refine ⟨TauCeti.complexToRealPi (Fin n) z, by simp [R_real, hz], ?_⟩
      ext k
      dsimp only
      rw [eval_coeffRealMvPoly, ContinuousLinearEquiv.symm_apply_apply,
        ← Sym.coeffEquiv_ofFn_apply]
      have hk := congrFun hzc k
      simp only [Function.comp_apply] at hk
      rw [hk, Complex.ofReal_re]
    · rintro ⟨w, hw, rfl⟩
      let z : Fin n → ℂ := (TauCeti.complexToRealPi (Fin n)).symm w
      have hc : Sym.coeffEquiv ℂ n (Sym.ofFn z) ∈
          (fun (b : Fin n → ℝ) (i : Fin n) ↦ (b i : ℂ)) '' coeffLocus n B := by
        rw [← hcomm]; exact ⟨z, hw, rfl⟩
      rcases hc with ⟨b, hb, hbz⟩
      have heq : (fun k : Fin n ↦ MvPolynomial.eval w (coeffRealMvPoly n k)) = b := by
        ext k
        rw [eval_coeffRealMvPoly, ← Sym.coeffEquiv_ofFn_apply]
        have hk := congrFun hbz.symm k
        rw [hk, Complex.ofReal_re]
      simpa only [heq] using hb
  rw [himg]
  exact hR.image_eval (coeffRealMvPoly n)

/-- For every positive degree $n \ge 1$ and every semialgebraic subset $B \subseteq \mathbb{C}$,
the coefficient locus `coeffLocus n B` is a semialgebraic subset of $\mathbb{R}^n$. -/
theorem isSemialgebraic_coeffLocus_of_one_le (n : ℕ) (hn : 1 ≤ n) {B : Set ℂ}
    (hB : IsComplexSemialgebraic B) :
    TauCeti.IsSemialgebraic (coeffLocus n B) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact isSemialgebraic_coeffLocus (m + 1) hB

end Papers.arxiv_2503_11252
