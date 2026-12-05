module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.Nat.Log

/-!
# Fast Algebraic Transforms: Multidimensional DFT, Oberst's Theorem, and FFT

Formalization of the Fourier-transform and tensor-convolution results from Section 5.2 of Alexis de
Colnet, Stefan Szeider, and Tianwei Zhang, *"Compilation and Fast Model Counting beyond CNF"*
(`arXiv:2502.00434`):

- **Group convolution and zero-padded multidimensional tensor convolution**: `groupConv`,
  `zeroPad`, and `tensorConv`, with `groupConv_eq_sum_add_eq` and
  `tensorConv_eq_groupConv_zeroPad`.
- **Multidimensional discrete Fourier transform and Oberst's theorem**: `dftMulti`, `invDftMulti`,
  `dftAxis`, `invDftAxis`, Fourier inversion (`invDftMulti_dftMulti`, `dftMulti_invDftMulti`),
  cyclic and zero-padded convolution theorems (`dftMulti_groupConv`,
  `groupConv_eq_invDftMulti_mul`, `tensorConv_eq_invDftMulti_zeroPad`), axis-by-axis 1D
  decomposition (`dftMulti_eq_fold_dftAxis`, `invDftMulti_eq_fold_invDftAxis`), and Oberst's
  theorem with exact addition and multiplication counts (`oberst_convolution_theorem`).
- **Cooley-Tukey radix-2 FFT, Bluestein 1D FFT, and multidimensional FFT**: `cooleyTukey`,
  `bluesteinDft`, `fftMulti`, `invFftMulti`, exact correctness against `ZMod.dft` and `dftMulti`,
  explicit operation-count bounds (`cooleyTukeyOps_eq`, `bluesteinDftOps_le`, `fftMultiOps_le`),
  the multidimensional tensor convolution FFT theorem (`tensorConv_fft_theorem`), and concrete
  witnesses.

## Main declarations

- `Papers.«arxiv-2502.00434».groupConv`, `Papers.«arxiv-2502.00434».groupConv_eq_sum_add_eq`
- `Papers.«arxiv-2502.00434».zeroPad`, `Papers.«arxiv-2502.00434».tensorConv`,
  `Papers.«arxiv-2502.00434».tensorConv_eq_invDftMulti_zeroPad`
- `Papers.«arxiv-2502.00434».dftMulti`, `Papers.«arxiv-2502.00434».invDftMulti`,
  `Papers.«arxiv-2502.00434».invDftMulti_dftMulti`,
  `Papers.«arxiv-2502.00434».dftMulti_invDftMulti`,
  `Papers.«arxiv-2502.00434».dftMulti_groupConv`,
  `Papers.«arxiv-2502.00434».groupConv_eq_invDftMulti_mul`
- `Papers.«arxiv-2502.00434».dftAxis`, `Papers.«arxiv-2502.00434».invDftAxis`,
  `Papers.«arxiv-2502.00434».dftMulti_eq_fold_dftAxis`, `Papers.«arxiv-2502.00434».oberstDftOps`,
  `Papers.«arxiv-2502.00434».oberst_convolution_theorem`
- `Papers.«arxiv-2502.00434».cooleyTukey`, `Papers.«arxiv-2502.00434».cooleyTukey_eq_dft`,
  `Papers.«arxiv-2502.00434».cooleyTukeyOps`, `Papers.«arxiv-2502.00434».cooleyTukeyOps_eq`
- `Papers.«arxiv-2502.00434».bluesteinDft`, `Papers.«arxiv-2502.00434».bluesteinDft_eq_dft`,
  `Papers.«arxiv-2502.00434».bluesteinDftOps`, `Papers.«arxiv-2502.00434».bluesteinDftOps_le`
- `Papers.«arxiv-2502.00434».fftMulti`, `Papers.«arxiv-2502.00434».invFftMulti`,
  `Papers.«arxiv-2502.00434».fftMulti_eq_dftMulti`,
  `Papers.«arxiv-2502.00434».invFftMulti_eq_invDftMulti`,
  `Papers.«arxiv-2502.00434».fftMultiOps_le`, `Papers.«arxiv-2502.00434».tensorConv_fft_theorem`

## Source correspondence

Formalizes the Fourier-transform and convolution theorems of Section 5.2
(`main.tex`, lines 1265–1314) of `arXiv:2502.00434`:

- `\label{polynomial-multiplication}` (lines 1265–1290): `tensorConv`, `zeroPad`, `dftMulti`,
  `invDftMulti`, `tensorConv_eq_invDftMulti_zeroPad`, `cooleyTukey`, `bluesteinDft`, `fftMulti`,
  `invFftMulti`, `tensorConv_fft_theorem`.
- `\label{convolution-theorem}` (lines 1307–1314): `groupConv`, `dftAxis`, `invDftAxis`,
  `dftMulti_eq_fold_dftAxis`, `oberstDftAdds`, `oberstDftMuls`, `oberstDftOps`, `oberstConvOps`,
  `oberst_convolution_theorem`.

## Formalization notes

- In line 1312 of `arXiv:2502.00434`, the operation count in Oberst's theorem is written with
  $(\sum_i d_i - 1)$ outside the sum; `oberstDftAdds_eq` and `oberstDftMuls_eq` record the exact
  axis-by-axis counts $|G| \sum_i (N_i - 1)$ additions and $|G| \sum_i N_i$ multiplications.
- In the Cooley-Tukey butterfly count, pairing $(k, k + 2^m)$ uses $3 \cdot 2^m$ operations per
  level (`cooleyTukeyOps_eq`: $3 m \cdot 2^{m-1}$, bounded above by $3 m \cdot 2^m$).
-/

public section

namespace Papers.arxiv_2502_00434

open Finset

/-! ### Group convolution and zero-padded multidimensional tensor convolution -/

section Convolution

/-- Cyclic convolution `(f * g) x = ∑ a : G, f a * g (x - a)` on a finite abelian group `G`. -/
def groupConv {G R : Type*} [Fintype G] [AddCommGroup G] [CommSemiring R]
    (f g : G → R) (x : G) : R :=
  ∑ a : G, f a * g (x - a)

theorem groupConv_def {G R : Type*} [Fintype G] [AddCommGroup G] [CommSemiring R]
    (f g : G → R) : groupConv f g = fun x ↦ ∑ a : G, f a * g (x - a) := by rfl

@[simp, grind =]
theorem groupConv_apply {G R : Type*} [Fintype G] [AddCommGroup G] [CommSemiring R]
    (f g : G → R) (x : G) : groupConv f g x = ∑ a : G, f a * g (x - a) := by rfl

/-- Cyclic group convolution expressed as a sum over all pairs `(a, b) : G × G` with `a + b = x`. -/
theorem groupConv_eq_sum_add_eq {G R : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    [CommSemiring R] (f g : G → R) (x : G) :
    groupConv f g x = ∑ p : G × G, if p.1 + p.2 = x then f p.1 * g p.2 else 0 := by
  rw [groupConv_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hiff : ∀ b : G, (a + b = x ↔ b = x - a) := fun b ↦
    ⟨fun h ↦ eq_sub_of_add_eq' h, fun h ↦ by rw [h, add_sub_cancel]⟩
  simp [hiff]

/-- Commutativity of cyclic group convolution over a commutative semiring. -/
theorem groupConv_comm {G R : Type*} [Fintype G] [AddCommGroup G] [CommSemiring R]
    (f g : G → R) : groupConv f g = groupConv g f := by
  ext x; refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun a ↦ ?_; simp [mul_comm]

/-- Transporting `groupConv` across an additive equivalence `e : G ≃+ H`. -/
theorem groupConv_map_addEquiv {G H R : Type*} [Fintype G] [Fintype H] [AddCommGroup G]
    [AddCommGroup H] [CommSemiring R] (e : G ≃+ H) (f g : G → R) (x : G) :
    groupConv f g x = groupConv (f ∘ e.symm) (g ∘ e.symm) (e x) := by
  refine (Fintype.sum_equiv e.toEquiv.symm (fun b ↦ f (e.symm b) * g (e.symm (e x - b)))
    (fun a ↦ f a * g (x - a)) fun b ↦ ?_).symm
  change f (e.symm b) * g (e.symm (e x - b)) = f (e.symm b) * g (x - e.symm b)
  rw [map_sub, e.symm_apply_apply]

/-- Zero-padding a `d`-dimensional tensor of shape `M` to shape `N` indexed by `∀ i, ZMod (N i)`. -/
def zeroPad {d : ℕ} {M : Fin d → ℕ} (N : Fin d → ℕ)
    {R : Type*} [Zero R] (A : (∀ i, Fin (M i)) → R) (x : ∀ i, ZMod (N i)) : R :=
  if h : ∀ i, (x i).val < M i then A (fun i ↦ ⟨(x i).val, h i⟩) else 0

theorem zeroPad_def {d : ℕ} {M : Fin d → ℕ} (N : Fin d → ℕ)
    {R : Type*} [Zero R] (A : (∀ i, Fin (M i)) → R) :
    zeroPad N A = fun x ↦
      if h : ∀ i, (x i).val < M i then A (fun i ↦ ⟨(x i).val, h i⟩) else 0 := by rfl

@[simp, grind =]
theorem zeroPad_apply {d : ℕ} {M : Fin d → ℕ} (N : Fin d → ℕ)
    {R : Type*} [Zero R] (A : (∀ i, Fin (M i)) → R) (x : ∀ i, ZMod (N i)) :
    zeroPad N A x = if h : ∀ i, (x i).val < M i then A (fun i ↦ ⟨(x i).val, h i⟩) else 0 := by rfl

/-- On indices within bounds `M i ≤ N i`, `zeroPad N A` recovers `A`. -/
theorem zeroPad_cast {d : ℕ} {M N : Fin d → ℕ} (hMN : ∀ i, M i ≤ N i)
    {R : Type*} [Zero R] (A : (∀ i, Fin (M i)) → R) (a : ∀ i, Fin (M i)) :
    zeroPad N A (fun i ↦ ((a i).val : ZMod (N i))) = A a := by
  have hlt : ∀ i, (((a i).val : ZMod (N i))).val < M i := fun i ↦ by
    rw [ZMod.val_natCast_of_lt ((a i).isLt.trans_le (hMN i))]; exact (a i).isLt
  rw [zeroPad_apply, dite_eq_left hlt]
  congr 1; ext i; exact ZMod.val_natCast_of_lt ((a i).isLt.trans_le (hMN i))

/-- Non-cyclic `d`-dimensional tensor convolution `(A * B)_n = ∑_{a + b = n} A_a * B_b`. -/
def tensorConv {d : ℕ} {MA MB : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A : (∀ i, Fin (MA i)) → R) (B : (∀ i, Fin (MB i)) → R)
    (n : ∀ i, Fin (MA i + MB i)) : R :=
  ∑ a : (∀ i, Fin (MA i)), ∑ b : (∀ i, Fin (MB i)),
    if (∀ i, (a i).val + (b i).val = (n i).val) then A a * B b else 0

theorem tensorConv_def {d : ℕ} {MA MB : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A : (∀ i, Fin (MA i)) → R) (B : (∀ i, Fin (MB i)) → R) :
    tensorConv A B = fun n ↦ ∑ a : (∀ i, Fin (MA i)), ∑ b : (∀ i, Fin (MB i)),
      if (∀ i, (a i).val + (b i).val = (n i).val) then A a * B b else 0 := by rfl

@[simp, grind =]
theorem tensorConv_apply {d : ℕ} {MA MB : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A : (∀ i, Fin (MA i)) → R) (B : (∀ i, Fin (MB i)) → R)
    (n : ∀ i, Fin (MA i + MB i)) :
    tensorConv A B n = ∑ a : (∀ i, Fin (MA i)), ∑ b : (∀ i, Fin (MB i)),
      if (∀ i, (a i).val + (b i).val = (n i).val) then A a * B b else 0 := by rfl

/-- Non-cyclic `d`-dimensional tensor convolution equals cyclic group convolution of the
zero-padded tensors on `∀ i, ZMod (N i)` whenever `N i = MA i + MB i`. -/
theorem tensorConv_eq_groupConv_zeroPad {d : ℕ} {MA MB N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (hN : ∀ i, N i = MA i + MB i) {R : Type*} [CommSemiring R]
    (A : (∀ i, Fin (MA i)) → R) (B : (∀ i, Fin (MB i)) → R)
    (n : ∀ i, Fin (MA i + MB i)) :
    tensorConv A B n =
      groupConv (zeroPad N A) (zeroPad N B) (fun i ↦ ((n i).val : ZMod (N i))) := by
  classical
  have hMA : ∀ i, MA i ≤ N i := fun i ↦ by rw [hN i]; exact Nat.le_add_right _ _
  have hMB : ∀ i, MB i ≤ N i := fun i ↦ by rw [hN i]; exact Nat.le_add_left _ _
  let ι : (∀ i, Fin (MA i)) → (∀ i, ZMod (N i)) := fun a i ↦ ((a i).val : ZMod (N i))
  have hι_inj : Function.Injective ι := fun a₁ a₂ heq ↦ by
    ext i
    have hi : ((a₁ i).val : ZMod (N i)) = ((a₂ i).val : ZMod (N i)) := congr_fun heq i
    have h1 := ZMod.val_natCast_of_lt ((a₁ i).isLt.trans_le (hMA i))
    have h2 := ZMod.val_natCast_of_lt ((a₂ i).isLt.trans_le (hMA i))
    rw [← h1, ← h2, hi]
  have hsplit :
      groupConv (zeroPad N A) (zeroPad N B) (fun i ↦ ((n i).val : ZMod (N i))) =
        ∑ a : (∀ i, Fin (MA i)),
          A a * zeroPad N B (fun i ↦ ((n i).val : ZMod (N i)) - ((a i).val : ZMod (N i))) := by
    rw [groupConv_apply, ← Fintype.sum_subset (s := Finset.univ.image ι) (fun x hx ↦ ?_)]
    · rw [Finset.sum_image (fun a _ b _ h ↦ hι_inj h)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change zeroPad N A (ι a) * zeroPad N B ((fun i ↦ ((n i).val : ZMod (N i))) - ι a) = _
      rw [zeroPad_cast hMA]; rfl
    · by_contra hmem
      have hlt : ∀ i, (x i).val < MA i := by
        by_contra hnot
        have hz : zeroPad N A x = 0 := by rw [zeroPad_apply, dite_eq_right hnot]
        apply hx; rw [hz, zero_mul]
      exact hmem (Finset.mem_image.2 ⟨fun i ↦ ⟨(x i).val, hlt i⟩, Finset.mem_univ _,
        funext fun i ↦ ZMod.natCast_zmod_val (x i)⟩)
  rw [hsplit, tensorConv_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hlt : ∀ i, (((n i).val : ZMod (N i)) - ((a i).val : ZMod (N i))).val < MB i
  · let b₀ : ∀ i, Fin (MB i) :=
      fun i ↦ ⟨(((n i).val : ZMod (N i)) - ((a i).val : ZMod (N i))).val, hlt i⟩
    have hb₀ : ∀ i, (a i).val + (b₀ i).val = (n i).val := fun i ↦ by
      have hmod : (((a i).val + (b₀ i).val : ℕ) : ZMod (N i)) = ((n i).val : ZMod (N i)) := by
        push_cast; simp [b₀]
      have h1 := ZMod.val_natCast_of_lt (show (a i).val + (b₀ i).val < N i by
        rw [hN i]; exact Nat.add_lt_add (a i).isLt (b₀ i).isLt)
      have h2 := ZMod.val_natCast_of_lt (show (n i).val < N i by rw [hN i]; exact (n i).isLt)
      rw [← h1, ← h2, hmod]
    have hb₀_uniq : ∀ b : (∀ i, Fin (MB i)),
        (∀ i, (a i).val + (b i).val = (n i).val) ↔ b = b₀ := fun b ↦
      ⟨fun hb ↦ funext fun i ↦ by have := hb i; have := hb₀ i; ext; omega, fun h ↦ h ▸ hb₀⟩
    symm
    simp_rw [hb₀_uniq]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ b₀), zeroPad_apply, dite_eq_left hlt]
  · rw [zeroPad_apply, dite_eq_right hlt, mul_zero]
    apply Finset.sum_eq_zero
    intro b _
    rw [ite_eq_right]
    intro heq
    exfalso
    apply hlt
    intro i
    have hm : ((a i).val : ZMod (N i)) + ((b i).val : ZMod (N i)) = ((n i).val : ZMod (N i)) := by
      rw [← Nat.cast_add, heq i]
    have hsub : ((n i).val : ZMod (N i)) - ((a i).val : ZMod (N i)) = ((b i).val : ZMod (N i)) :=
      (eq_sub_of_add_eq' hm).symm
    rw [hsub, ZMod.val_natCast_of_lt ((b i).isLt.trans_le (hMB i))]
    exact (b i).isLt

end Convolution

/-! ### Multidimensional DFT, axis-by-axis decomposition, and Oberst's theorem -/

section MultidimensionalDFT

/-- `d`-dimensional discrete Fourier transform on `∀ i : Fin d, ZMod (N i)` defined via
`ZMod.stdAddChar`. -/
noncomputable def dftMulti {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (x : (∀ i, ZMod (N i)) → ℂ) (k : ∀ i, ZMod (N i)) : ℂ :=
  ∑ n : (∀ i, ZMod (N i)), (∏ i : Fin d, ZMod.stdAddChar (-(n i * k i))) * x n

theorem dftMulti_def {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (x : (∀ i, ZMod (N i)) → ℂ) :
    dftMulti x = fun k ↦
      ∑ n : (∀ i, ZMod (N i)), (∏ i : Fin d, ZMod.stdAddChar (-(n i * k i))) * x n := by rfl

@[simp, grind =]
theorem dftMulti_apply {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (x : (∀ i, ZMod (N i)) → ℂ) (k : ∀ i, ZMod (N i)) :
    dftMulti x k =
      ∑ n : (∀ i, ZMod (N i)), (∏ i : Fin d, ZMod.stdAddChar (-(n i * k i))) * x n := by rfl

/-- `d`-dimensional inverse discrete Fourier transform on `∀ i : Fin d, ZMod (N i)`. -/
noncomputable def invDftMulti {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (y : (∀ i, ZMod (N i)) → ℂ) (k : ∀ i, ZMod (N i)) : ℂ :=
  (∏ i : Fin d, (N i : ℂ))⁻¹ *
    ∑ n : (∀ i, ZMod (N i)), (∏ i : Fin d, ZMod.stdAddChar (n i * k i)) * y n

theorem invDftMulti_def {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (y : (∀ i, ZMod (N i)) → ℂ) :
    invDftMulti y = fun k ↦ (∏ i : Fin d, (N i : ℂ))⁻¹ *
      ∑ n : (∀ i, ZMod (N i)), (∏ i : Fin d, ZMod.stdAddChar (n i * k i)) * y n := by rfl

@[simp, grind =]
theorem invDftMulti_apply {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (y : (∀ i, ZMod (N i)) → ℂ) (k : ∀ i, ZMod (N i)) :
    invDftMulti y k = (∏ i : Fin d, (N i : ℂ))⁻¹ *
      ∑ n : (∀ i, ZMod (N i)), (∏ i : Fin d, ZMod.stdAddChar (n i * k i)) * y n := by rfl

private lemma sum_stdAddChar_mul_eq_ite {M : ℕ} [NeZero M] (t : ZMod M) :
    ∑ m : ZMod M, ZMod.stdAddChar (t * m) = if t = 0 then (M : ℂ) else 0 := by
  split_ifs with ht
  · simp [ht]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M ht)

private lemma sum_prod_stdAddChar_eq_ite {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (u : ∀ i, ZMod (N i)) :
    ∑ m : (∀ i, ZMod (N i)), ∏ i : Fin d, ZMod.stdAddChar (u i * m i) =
      if u = 0 then ∏ i : Fin d, (N i : ℂ) else 0 := by
  rw [(Fintype.prod_sum (fun i mi ↦ ZMod.stdAddChar (u i * mi))).symm]
  simp_rw [sum_stdAddChar_mul_eq_ite]
  split_ifs with hu
  · simp [hu]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hu
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

private lemma prod_natCast_ne_zero {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    (∏ i : Fin d, (N i : ℂ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (NeZero.ne (N i))

private lemma dftMulti_ortho_aux {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (s : ℤ) (hs : s = 1 ∨ s = -1) (z : (∀ i, ZMod (N i)) → ℂ) (k : ∀ i, ZMod (N i)) :
    (∏ i : Fin d, (N i : ℂ))⁻¹ *
        ∑ m : (∀ i, ZMod (N i)), (∏ i : Fin d, ZMod.stdAddChar (s • (m i * k i))) *
          ∑ n : (∀ i, ZMod (N i)), (∏ i : Fin d, ZMod.stdAddChar ((-s) • (n i * m i))) * z n =
      z k := by
  have hsum :
      (∑ m : (∀ i, ZMod (N i)), (∏ i : Fin d, ZMod.stdAddChar (s • (m i * k i))) *
        ∑ n : (∀ i, ZMod (N i)), (∏ i : Fin d, ZMod.stdAddChar ((-s) • (n i * m i))) * z n) =
        (∏ i : Fin d, (N i : ℂ)) * z k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ n : (∀ i, ZMod (N i)),
        (∑ m : (∀ i, ZMod (N i)),
          (∏ i : Fin d, ZMod.stdAddChar (s • (m i * k i))) *
            ((∏ i : Fin d, ZMod.stdAddChar ((-s) • (n i * m i))) * z n)) =
          (if n = k then ∏ i : Fin d, (N i : ℂ) else 0) * z n := by
      intro n
      have hterm : ∀ m : (∀ i, ZMod (N i)),
          (∏ i : Fin d, ZMod.stdAddChar (s • (m i * k i))) *
            ((∏ i : Fin d, ZMod.stdAddChar ((-s) • (n i * m i))) * z n) =
            (∏ i : Fin d, ZMod.stdAddChar ((s • (k i - n i)) * m i)) * z n := by
        intro m
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← AddChar.map_add_eq_mul]; congr 1
        simp only [zsmul_eq_mul, Int.cast_neg]; ring
      simp_rw [hterm, ← Finset.sum_mul, sum_prod_stdAddChar_eq_ite]
      have h0 : (fun i ↦ s • (k i - n i)) = 0 ↔ n = k := by
        rcases hs with rfl | rfl <;> simp [funext_iff, sub_eq_zero, eq_comm]
      simp only [h0]
    simp_rw [hinner, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k)]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (prod_natCast_ne_zero N), one_mul]

/-- Multidimensional Fourier inversion: `invDftMulti (dftMulti x) = x`. -/
theorem invDftMulti_dftMulti {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (x : (∀ i, ZMod (N i)) → ℂ) :
    invDftMulti (dftMulti x) = x := by
  ext k
  simpa [invDftMulti_apply, dftMulti_apply] using dftMulti_ortho_aux 1 (Or.inl rfl) x k

/-- Multidimensional Fourier inversion: `dftMulti (invDftMulti y) = y`. -/
theorem dftMulti_invDftMulti {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (y : (∀ i, ZMod (N i)) → ℂ) :
    dftMulti (invDftMulti y) = y := by
  ext k
  have h := dftMulti_ortho_aux (-1) (Or.inr rfl) y k
  simp only [neg_smul, one_smul, neg_neg] at h
  rw [dftMulti_apply]
  simp_rw [invDftMulti_apply, mul_left_comm _ ((∏ i : Fin d, (N i : ℂ))⁻¹), ← Finset.mul_sum]
  exact h

/-- Multidimensional cyclic convolution theorem:
`dftMulti (groupConv f g) k = dftMulti f k * dftMulti g k`. -/
theorem dftMulti_groupConv {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (f g : (∀ i, ZMod (N i)) → ℂ) (k : ∀ i, ZMod (N i)) :
    dftMulti (groupConv f g) k = dftMulti f k * dftMulti g k := by
  rw [dftMulti_apply]
  simp_rw [groupConv_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ a : (∀ i, ZMod (N i)),
      (∑ n : (∀ i, ZMod (N i)),
        (∏ i : Fin d, ZMod.stdAddChar (-(n i * k i))) * (f a * g (n - a))) =
        ((∏ i : Fin d, ZMod.stdAddChar (-(a i * k i))) * f a) * dftMulti g k := by
    intro a
    refine (Fintype.sum_equiv (Equiv.addLeft a)
      (fun b ↦ (∏ i : Fin d, ZMod.stdAddChar (-((a i + b i) * k i))) * (f a * g b))
      (fun n ↦ (∏ i : Fin d, ZMod.stdAddChar (-(n i * k i))) * (f a * g (n - a)))
      fun b ↦ by simp [add_sub_cancel_left]).symm.trans ?_
    have hterm : ∀ b : (∀ i, ZMod (N i)),
        (∏ i : Fin d, ZMod.stdAddChar (-((a i + b i) * k i))) * (f a * g b) =
          ((∏ i : Fin d, ZMod.stdAddChar (-(a i * k i))) * f a) *
            ((∏ i : Fin d, ZMod.stdAddChar (-(b i * k i))) * g b) := by
      intro b
      have hprod : (∏ i : Fin d, ZMod.stdAddChar (-((a i + b i) * k i))) =
          (∏ i : Fin d, ZMod.stdAddChar (-(a i * k i))) *
            (∏ i : Fin d, ZMod.stdAddChar (-(b i * k i))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      rw [hprod]; ring
    simp_rw [hterm, ← Finset.mul_sum, dftMulti_apply]
  simp_rw [hinner, ← Finset.sum_mul, dftMulti_apply]

/-- Cyclic group convolution on `∀ i, ZMod (N i)` recovered via inverse multidimensional DFT. -/
theorem groupConv_eq_invDftMulti_mul {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (f g : (∀ i, ZMod (N i)) → ℂ) :
    groupConv f g = invDftMulti (fun k ↦ dftMulti f k * dftMulti g k) := by
  rw [← invDftMulti_dftMulti (groupConv f g)]
  congr 1; ext k; exact dftMulti_groupConv f g k

/-- Zero-padded `d`-dimensional tensor convolution theorem over `ℂ` when `N i = MA i + MB i`. -/
theorem tensorConv_eq_invDftMulti_zeroPad {d : ℕ} {MA MB N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (hN : ∀ i, N i = MA i + MB i)
    (A : (∀ i, Fin (MA i)) → ℂ) (B : (∀ i, Fin (MB i)) → ℂ)
    (n : ∀ i, Fin (MA i + MB i)) :
    tensorConv A B n =
      invDftMulti (fun k ↦ dftMulti (zeroPad N A) k * dftMulti (zeroPad N B) k)
        (fun i ↦ ((n i).val : ZMod (N i))) := by
  rw [tensorConv_eq_groupConv_zeroPad hN, groupConv_eq_invDftMulti_mul]

/-- One-dimensional DFT applied along axis `i₀` of a `d`-dimensional array. -/
noncomputable def dftAxis {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)] (i₀ : Fin d)
    (x : (∀ i, ZMod (N i)) → ℂ) (k : ∀ i, ZMod (N i)) : ℂ :=
  ZMod.dft (fun t : ZMod (N i₀) ↦ x (Function.update k i₀ t)) (k i₀)

theorem dftAxis_def {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)] (i₀ : Fin d)
    (x : (∀ i, ZMod (N i)) → ℂ) :
    dftAxis i₀ x = fun k ↦ ZMod.dft (fun t ↦ x (Function.update k i₀ t)) (k i₀) := by rfl

@[simp, grind =]
theorem dftAxis_apply {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)] (i₀ : Fin d)
    (x : (∀ i, ZMod (N i)) → ℂ) (k : ∀ i, ZMod (N i)) :
    dftAxis i₀ x k = ZMod.dft (fun t ↦ x (Function.update k i₀ t)) (k i₀) := by rfl

/-- One-dimensional inverse DFT applied along axis `i₀` of a `d`-dimensional array. -/
noncomputable def invDftAxis {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)] (i₀ : Fin d)
    (y : (∀ i, ZMod (N i)) → ℂ) (k : ∀ i, ZMod (N i)) : ℂ :=
  ZMod.dft.symm (fun t : ZMod (N i₀) ↦ y (Function.update k i₀ t)) (k i₀)

theorem invDftAxis_def {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)] (i₀ : Fin d)
    (y : (∀ i, ZMod (N i)) → ℂ) :
    invDftAxis i₀ y = fun k ↦ ZMod.dft.symm (fun t ↦ y (Function.update k i₀ t)) (k i₀) := by rfl

@[simp, grind =]
theorem invDftAxis_apply {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)] (i₀ : Fin d)
    (y : (∀ i, ZMod (N i)) → ℂ) (k : ∀ i, ZMod (N i)) :
    invDftAxis i₀ y k = ZMod.dft.symm (fun t ↦ y (Function.update k i₀ t)) (k i₀) := by rfl

private noncomputable def axisStep {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (scale : Fin d → ℂ) (sgn : ℤ) (i₀ : Fin d)
    (u : (∀ i, ZMod (N i)) → ℂ) (k : ∀ i, ZMod (N i)) : ℂ :=
  scale i₀ * ∑ t : ZMod (N i₀),
    ZMod.stdAddChar (sgn • (t * k i₀)) * u (Function.update k i₀ t)

private lemma update_cond_iff {d : ℕ} {N : Fin d → ℕ} {m : ℕ} (hm : m < d)
    (k : ∀ i, ZMod (N i)) (t : ZMod (N ⟨m, hm⟩)) (a : ∀ i, ZMod (N i)) :
    (∀ i : Fin d, m ≤ i.val → a i = Function.update k ⟨m, hm⟩ t i) ↔
      (∀ i : Fin d, m + 1 ≤ i.val → a i = k i) ∧ a ⟨m, hm⟩ = t := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, by simpa using h ⟨m, hm⟩ le_rfl⟩
    have hne : i ≠ ⟨m, hm⟩ := fun heq ↦ by subst heq; exact absurd hi (Nat.not_succ_le_self m)
    rw [h i (Nat.le_of_succ_le hi), Function.update_of_ne hne]
  · rintro ⟨h1, h2⟩ i hi
    by_cases heq : i = ⟨m, hm⟩
    · subst heq; simpa using h2
    · have hne : i.val ≠ m := fun hv ↦ heq (Fin.ext hv)
      rw [Function.update_of_ne heq]; exact h1 i (by omega)

private lemma prod_lt_succ_eq {d : ℕ} {α : Type*} [CommMonoid α] (m : ℕ) (hm : m < d)
    (g : Fin d → α) :
    g ⟨m, hm⟩ * (∏ i : Fin d, if i.val < m then g i else 1) =
      ∏ i : Fin d, if i.val < m + 1 then g i else 1 := by
  let i₀ : Fin d := ⟨m, hm⟩
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  dsimp only [i₀]
  rw [ite_eq_left (Nat.lt_succ_self m)]
  congr 1
  conv_lhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  dsimp only [i₀]
  rw [ite_eq_right (Nat.lt_irrefl m), one_mul]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hne : i.val ≠ m := fun hv ↦ (Finset.mem_erase.1 hi).1 (Fin.ext (by simpa [i₀] using hv))
  have hilt : (i.val < m + 1 ↔ i.val < m) := by omega
  simp only [hilt]

private lemma foldl_axisStep_take {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (scale : Fin d → ℂ) (sgn : ℤ) (u : (∀ i, ZMod (N i)) → ℂ) :
    ∀ (m : ℕ), m ≤ d → ∀ k : ∀ i, ZMod (N i),
      ((List.finRange d).take m).foldl (fun acc i ↦ axisStep scale sgn i acc) u k =
        (∏ i : Fin d, if i.val < m then scale i else 1) *
          ∑ a ∈ Finset.univ.filter
              (fun a : (∀ i, ZMod (N i)) ↦ ∀ i : Fin d, m ≤ i.val → a i = k i),
            (∏ i : Fin d, if i.val < m then ZMod.stdAddChar (sgn • (a i * k i)) else 1) * u a := by
  intro m hm
  induction m with
  | zero =>
    intro k
    have hfilt :
        Finset.univ.filter (fun a : (∀ i, ZMod (N i)) ↦ ∀ i : Fin d, 0 ≤ i.val → a i = k i) =
          {k} := by ext a; simp [funext_iff]
    rw [List.take_zero, List.foldl_nil, hfilt, Finset.sum_singleton]
    simp
  | succ m ih =>
    intro k
    have hm_lt : m < d := hm
    have htake : (List.finRange d).take (m + 1) =
        (List.finRange d).take m ++ [⟨m, hm_lt⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hm_lt]), List.getElem_finRange]
      rfl
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, axisStep]
    let i₀ : Fin d := ⟨m, hm_lt⟩
    have hstep : ∀ t : ZMod (N i₀),
        ZMod.stdAddChar (sgn • (t * k i₀)) *
          ((List.finRange d).take m).foldl (fun acc i ↦ axisStep scale sgn i acc) u
            (Function.update k i₀ t) =
          (∏ i : Fin d, if i.val < m then scale i else 1) *
            ∑ a : (∀ i, ZMod (N i)),
              if (∀ i : Fin d, m ≤ i.val → a i = Function.update k i₀ t i) then
                ZMod.stdAddChar (sgn • (t * k i₀)) *
                  ((∏ i : Fin d, if i.val < m then ZMod.stdAddChar (sgn • (a i * k i)) else 1) *
                    u a)
              else 0 := by
      intro t
      rw [ih (Nat.le_of_lt hm_lt) (Function.update k i₀ t), mul_left_comm, Finset.mul_sum,
        ← Finset.sum_filter]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 2
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs with hilt
      · have hne : i ≠ i₀ := fun heq ↦ by rw [heq] at hilt; exact Nat.lt_irrefl m hilt
        rw [Function.update_of_ne hne]
      · rfl
    rw [show (∑ t : ZMod (N ⟨m, hm_lt⟩), ZMod.stdAddChar (sgn • (t * k ⟨m, hm_lt⟩)) *
          ((List.finRange d).take m).foldl (fun acc i ↦ axisStep scale sgn i acc) u
            (Function.update k ⟨m, hm_lt⟩ t)) =
        (∏ i : Fin d, if i.val < m then scale i else 1) *
          ∑ t : ZMod (N i₀), ∑ a : (∀ i, ZMod (N i)),
            if (∀ i : Fin d, m ≤ i.val → a i = Function.update k i₀ t i) then
              ZMod.stdAddChar (sgn • (t * k i₀)) *
                ((∏ i : Fin d, if i.val < m then ZMod.stdAddChar (sgn • (a i * k i)) else 1) *
                  u a)
            else 0 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ hstep t]
    rw [← mul_assoc]
    dsimp only [i₀]
    rw [prod_lt_succ_eq m hm_lt scale]
    congr 1; rw [Finset.sum_comm]
    have houter : ∀ a : (∀ i, ZMod (N i)),
        (∑ t : ZMod (N i₀),
          if (∀ i : Fin d, m ≤ i.val → a i = Function.update k i₀ t i) then
            ZMod.stdAddChar (sgn • (t * k i₀)) *
              ((∏ i : Fin d, if i.val < m then ZMod.stdAddChar (sgn • (a i * k i)) else 1) * u a)
          else 0) =
          if (∀ i : Fin d, m + 1 ≤ i.val → a i = k i) then
            (∏ i : Fin d, if i.val < m + 1 then ZMod.stdAddChar (sgn • (a i * k i)) else 1) * u a
          else 0 := by
      intro a
      dsimp only [i₀]
      simp_rw [update_cond_iff hm_lt k _ a]
      by_cases h1 : ∀ i : Fin d, m + 1 ≤ i.val → a i = k i
      · simp_rw [and_iff_right h1]
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ite_eq_left h1, ← mul_assoc,
          prod_lt_succ_eq m hm_lt (fun i ↦ ZMod.stdAddChar (sgn • (a i * k i)))]
      · rw [ite_eq_right h1]; exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun h ↦ h1 h.1
    rw [Finset.sum_congr rfl fun a _ ↦ houter a, ← Finset.sum_filter]

/-- `dftMulti` equals iterating the 1D transform `dftAxis` across all axes `0, ..., d - 1`. -/
theorem dftMulti_eq_fold_dftAxis {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (x : (∀ i, ZMod (N i)) → ℂ) :
    dftMulti x = (List.finRange d).foldl (fun acc i ↦ dftAxis i acc) x := by
  have hax : (fun acc i ↦ dftAxis (N := N) i acc) =
      (fun acc i ↦ axisStep (fun _ ↦ 1) (-1) i acc) := by
    funext acc i k; rw [dftAxis_apply, ZMod.dft_apply, axisStep, one_mul]
    simp [smul_eq_mul]
  rw [hax]; ext k
  have h := foldl_axisStep_take (fun _ ↦ 1) (-1) x d le_rfl k
  rw [List.take_of_length_le (by simp)] at h
  rw [h, dftMulti_apply]
  have hfilt :
      Finset.univ.filter (fun a : (∀ i, ZMod (N i)) ↦ ∀ i : Fin d, d ≤ i.val → a i = k i) =
        Finset.univ := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fun i hi ↦ absurd hi (not_le.2 i.isLt)
  rw [hfilt]; simp only [ite_self, Finset.prod_const_one, one_mul, neg_smul, one_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ (ite_eq_left i.isLt).symm

/-- `invDftMulti` equals iterating the 1D inverse transform `invDftAxis` across all axes. -/
theorem invDftMulti_eq_fold_invDftAxis {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (y : (∀ i, ZMod (N i)) → ℂ) :
    invDftMulti y = (List.finRange d).foldl (fun acc i ↦ invDftAxis i acc) y := by
  have hax : (fun acc i ↦ invDftAxis (N := N) i acc) =
      (fun acc i ↦ axisStep (fun i ↦ (N i : ℂ)⁻¹) 1 i acc) := by
    funext acc i k; rw [invDftAxis_apply, ZMod.invDFT_apply, axisStep, smul_eq_mul]
    simp [smul_eq_mul]
  rw [hax]; ext k
  have h := foldl_axisStep_take (fun i ↦ (N i : ℂ)⁻¹) 1 y d le_rfl k
  rw [List.take_of_length_le (by simp)] at h
  rw [h, invDftMulti_apply]
  have hfilt :
      Finset.univ.filter (fun a : (∀ i, ZMod (N i)) ↦ ∀ i : Fin d, d ≤ i.val → a i = k i) =
        Finset.univ := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fun i hi ↦ absurd hi (not_le.2 i.isLt)
  rw [hfilt, ← Finset.prod_inv_distrib]
  simp only [one_smul]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ (ite_eq_left i.isLt).symm
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ (ite_eq_left i.isLt).symm

end MultidimensionalDFT

/-! ### Oberst's theorem and direct axis-by-axis operation counts -/

section OberstTheorem

/-- Number of additions in a direct 1D DFT of size `M`. -/
def directDft1dAdds (M : ℕ) : ℕ := M * (M - 1)

/-- Number of multiplications in a direct 1D DFT of size `M`. -/
def directDft1dMuls (M : ℕ) : ℕ := M * M

/-- Total elementary additions and multiplications in a direct 1D DFT of size `M`. -/
def directDft1dOps (M : ℕ) : ℕ := directDft1dAdds M + directDft1dMuls M

/-- Exact number of additions in axis-by-axis direct 1D DFTs on `∀ i, ZMod (N i)`. -/
def oberstDftAdds {d : ℕ} (N : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, N j) * directDft1dAdds (N i)

/-- Exact number of multiplications in axis-by-axis direct 1D DFTs on `∀ i, ZMod (N i)`. -/
def oberstDftMuls {d : ℕ} (N : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, N j) * directDft1dMuls (N i)

/-- Total elementary operations of one axis-by-axis direct `d`-dimensional DFT. -/
def oberstDftOps {d : ℕ} (N : Fin d → ℕ) : ℕ := oberstDftAdds N + oberstDftMuls N

/-- Total elementary operations to compute `groupConv` via two forward axis-by-axis DFTs,
`|G|` pointwise multiplications, one inverse axis-by-axis DFT, and `|G|` normalization scalings. -/
def oberstConvOps {d : ℕ} (N : Fin d → ℕ) : ℕ := 3 * oberstDftOps N + 2 * (∏ i, N i)

/-- Exact addition count for one forward axis-by-axis DFT: `|G| * ∑ i, (N i - 1)`. -/
theorem oberstDftAdds_eq {d : ℕ} (N : Fin d → ℕ) :
    oberstDftAdds N = (∏ i, N i) * ∑ i, (N i - 1) := by
  rw [oberstDftAdds, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [directDft1dAdds, ← mul_assoc, Finset.prod_erase_mul Finset.univ N (Finset.mem_univ i)]

/-- Exact multiplication count for one forward axis-by-axis DFT: `|G| * ∑ i, N i`. -/
theorem oberstDftMuls_eq {d : ℕ} (N : Fin d → ℕ) :
    oberstDftMuls N = (∏ i, N i) * ∑ i, N i := by
  rw [oberstDftMuls, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [directDft1dMuls, ← mul_assoc, Finset.prod_erase_mul Finset.univ N (Finset.mem_univ i)]

/-- Upper bound `oberstDftOps N ≤ 2 * (∏ i, N i) * ∑ i, N i` for one axis-by-axis DFT. -/
theorem oberstDftOps_le {d : ℕ} (N : Fin d → ℕ) :
    oberstDftOps N ≤ 2 * (∏ i, N i) * ∑ i, N i := by
  rw [oberstDftOps, oberstDftAdds_eq, oberstDftMuls_eq]
  have hle : ∑ i : Fin d, (N i - 1) ≤ ∑ i : Fin d, N i :=
    Finset.sum_le_sum fun i _ ↦ Nat.sub_le (N i) 1
  calc
    (∏ i, N i) * ∑ i, (N i - 1) + (∏ i, N i) * ∑ i, N i
      ≤ (∏ i, N i) * ∑ i, N i + (∏ i, N i) * ∑ i, N i := by gcongr
    _ = 2 * (∏ i, N i) * ∑ i, N i := by ring

/-- Upper bound `oberstConvOps N ≤ 6 * (∏ i, N i) * ∑ i, N i + 2 * (∏ i, N i)`. -/
theorem oberstConvOps_le {d : ℕ} (N : Fin d → ℕ) :
    oberstConvOps N ≤ 6 * (∏ i, N i) * ∑ i, N i + 2 * (∏ i, N i) := by
  rw [oberstConvOps]
  calc
    3 * oberstDftOps N + 2 * ∏ i, N i
      ≤ 3 * (2 * (∏ i, N i) * ∑ i, N i) + 2 * ∏ i, N i := by gcongr; exact oberstDftOps_le N
    _ = 6 * (∏ i, N i) * ∑ i, N i + 2 * ∏ i, N i := by ring

/-- **Oberst's Convolution Theorem**: for any finite abelian group `G` isomorphic to
`∀ i : Fin d, ZMod (N i)` via `e`, cyclic convolution `groupConv f g` is computed via axis-by-axis
1D DFTs and inverse 1D DFTs in `oberstConvOps N = O(|G| * ∑ i, N i)` elementary operations. -/
theorem oberst_convolution_theorem {G : Type*} [Fintype G] [AddCommGroup G]
    {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)] (e : G ≃+ ∀ i, ZMod (N i))
    (f g : G → ℂ) :
    (∀ x : G, groupConv f g x =
      (List.finRange d).foldl (fun acc i ↦ invDftAxis i acc)
        (fun k ↦ (List.finRange d).foldl (fun acc i ↦ dftAxis i acc) (f ∘ e.symm) k *
          (List.finRange d).foldl (fun acc i ↦ dftAxis i acc) (g ∘ e.symm) k)
        (e x)) ∧
      oberstConvOps N ≤ 6 * Fintype.card G * ∑ i, N i + 2 * Fintype.card G := by
  have hcard : Fintype.card G = ∏ i, N i := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_pi]; simp [ZMod.card]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [groupConv_map_addEquiv e f g x, groupConv_eq_invDftMulti_mul,
      ← dftMulti_eq_fold_dftAxis, ← dftMulti_eq_fold_dftAxis, ← invDftMulti_eq_fold_invDftAxis]
  · rw [hcard]; exact oberstConvOps_le N

end OberstTheorem

/-! ### Cooley-Tukey radix-2 FFT, Bluestein 1D FFT, and multidimensional FFT -/

section FastFourierTransform

/-- Explicit radix-2 Cooley-Tukey FFT on `ZMod (2 ^ m) → ℂ` using half-size butterfly pairs. -/
noncomputable def cooleyTukey : (m : ℕ) → (ZMod (2 ^ m) → ℂ) → (ZMod (2 ^ m) → ℂ)
  | 0, f => f
  | m + 1, f =>
    let evenHat := cooleyTukey m (fun j : ZMod (2 ^ m) ↦ f (2 * (j.val : ZMod (2 ^ (m + 1)))))
    let oddHat := cooleyTukey m (fun j : ZMod (2 ^ m) ↦ f (2 * (j.val : ZMod (2 ^ (m + 1))) + 1))
    fun k ↦
      let k' : ZMod (2 ^ m) := (k.val : ZMod (2 ^ m))
      let w : ℂ := ZMod.stdAddChar (-(k'.val : ZMod (2 ^ (m + 1))))
      if k.val < 2 ^ m then evenHat k' + w * oddHat k'
      else evenHat k' - w * oddHat k'

@[simp, grind =]
theorem cooleyTukey_zero (f : ZMod (2 ^ 0) → ℂ) : cooleyTukey 0 f = f := by rfl

theorem cooleyTukey_succ (m : ℕ) (f : ZMod (2 ^ (m + 1)) → ℂ) (k : ZMod (2 ^ (m + 1))) :
    cooleyTukey (m + 1) f k =
      let evenHat := cooleyTukey m (fun j : ZMod (2 ^ m) ↦ f (2 * (j.val : ZMod (2 ^ (m + 1)))))
      let oddHat :=
        cooleyTukey m (fun j : ZMod (2 ^ m) ↦ f (2 * (j.val : ZMod (2 ^ (m + 1))) + 1))
      let k' : ZMod (2 ^ m) := (k.val : ZMod (2 ^ m))
      let w : ℂ := ZMod.stdAddChar (-(k'.val : ZMod (2 ^ (m + 1))))
      if k.val < 2 ^ m then evenHat k' + w * oddHat k'
      else evenHat k' - w * oddHat k' := by rfl

private def paritySplitEquiv (m : ℕ) : ZMod (2 ^ m) ⊕ ZMod (2 ^ m) ≃ ZMod (2 ^ (m + 1)) where
  toFun
    | Sum.inl j => ((2 * j.val : ℕ) : ZMod (2 ^ (m + 1)))
    | Sum.inr j => ((2 * j.val + 1 : ℕ) : ZMod (2 ^ (m + 1)))
  invFun x :=
    if x.val % 2 = 0 then Sum.inl ((x.val / 2 : ℕ) : ZMod (2 ^ m))
    else Sum.inr ((x.val / 2 : ℕ) : ZMod (2 ^ m))
  left_inv s := by
    rcases s with j | j
    · have hj : 2 * j.val < 2 ^ (m + 1) := by have := ZMod.val_lt j; rw [pow_succ']; omega
      simp only [ZMod.val_natCast_of_lt hj, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_right _ (by norm_num : 0 < 2), ZMod.natCast_zmod_val]
    · have hj : 2 * j.val + 1 < 2 ^ (m + 1) := by have := ZMod.val_lt j; rw [pow_succ']; omega
      have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
      simp only [ZMod.val_natCast_of_lt hj, hmod, ↓reduceIte, hdiv, ZMod.natCast_zmod_val]
  right_inv x := by
    have hx : x.val / 2 < 2 ^ m := by
      have hlt : x.val < 2 * 2 ^ m := by simpa [pow_succ'] using ZMod.val_lt x
      omega
    have hv := ZMod.val_natCast_of_lt hx
    by_cases hmod : x.val % 2 = 0
    · simp only [hmod, ↓reduceIte, hv]
      have hdiv : 2 * (x.val / 2) = x.val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]
    · simp only [hmod, ↓reduceIte, hv]
      have hdiv : 2 * (x.val / 2) + 1 = x.val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]

private lemma stdAddChar_two_mul_eq (m : ℕ) (j : ZMod (2 ^ m)) (k : ZMod (2 ^ (m + 1))) :
    ZMod.stdAddChar (-((2 * (j.val : ZMod (2 ^ (m + 1)))) * k)) =
      ZMod.stdAddChar (-(j * (k.val : ZMod (2 ^ m)))) := by
  have hk : k = (k.val : ZMod (2 ^ (m + 1))) := (ZMod.natCast_zmod_val k).symm
  have hj : j = (j.val : ZMod (2 ^ m)) := (ZMod.natCast_zmod_val j).symm
  conv_lhs => rw [hk]
  conv_rhs => rw [hj]
  have hL : (-((2 * (j.val : ZMod (2 ^ (m + 1)))) * (k.val : ZMod (2 ^ (m + 1))))) =
      (((-(2 * (j.val : ℤ) * (k.val : ℤ))) : ℤ) : ZMod (2 ^ (m + 1))) := by push_cast; ring
  have hR : (-((j.val : ZMod (2 ^ m)) * (k.val : ZMod (2 ^ m)))) =
      (((-( (j.val : ℤ) * (k.val : ℤ))) : ℤ) : ZMod (2 ^ m)) := by push_cast; ring
  rw [hL, hR, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1; push_cast; rw [pow_succ' (2 : ℂ) m]; field_simp

/-- Correctness of the radix-2 Cooley-Tukey FFT: `cooleyTukey m f = ZMod.dft f`. -/
theorem cooleyTukey_eq_dft : ∀ (m : ℕ) (f : ZMod (2 ^ m) → ℂ), cooleyTukey m f = ZMod.dft f
  | 0, f => by
    ext k
    have hk : k = 0 := Subsingleton.elim (α := ZMod 1) k 0
    subst hk; rw [cooleyTukey_zero, ZMod.dft_apply_zero]
    simp [Subsingleton.elim (α := ZMod 1) _ 0]
  | m + 1, f => by
    ext k
    rw [cooleyTukey_succ, ZMod.dft_apply]
    have hsplit :
        (∑ j : ZMod (2 ^ (m + 1)), ZMod.stdAddChar (-(j * k)) • f j) =
          (∑ j : ZMod (2 ^ m),
            ZMod.stdAddChar (-((2 * (j.val : ZMod (2 ^ (m + 1)))) * k)) *
              f (2 * (j.val : ZMod (2 ^ (m + 1))))) +
            ZMod.stdAddChar (-k) *
              (∑ j : ZMod (2 ^ m),
                ZMod.stdAddChar (-((2 * (j.val : ZMod (2 ^ (m + 1)))) * k)) *
                  f (2 * (j.val : ZMod (2 ^ (m + 1))) + 1)) := by
      have heq := (Fintype.sum_equiv (paritySplitEquiv m)
        (fun s ↦ match s with
          | Sum.inl j => ZMod.stdAddChar (-((2 * (j.val : ZMod (2 ^ (m + 1)))) * k)) *
              f (2 * (j.val : ZMod (2 ^ (m + 1))))
          | Sum.inr j => ZMod.stdAddChar (-((2 * (j.val : ZMod (2 ^ (m + 1))) + 1) * k)) *
              f (2 * (j.val : ZMod (2 ^ (m + 1))) + 1))
        (fun j ↦ ZMod.stdAddChar (-(j * k)) • f j)
        fun s ↦ by rcases s with j | j <;> simp [paritySplitEquiv, smul_eq_mul]).symm
      rw [heq, Fintype.sum_sum_type, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only
      have hchar : ZMod.stdAddChar (-((2 * (j.val : ZMod (2 ^ (m + 1))) + 1) * k)) =
          ZMod.stdAddChar (-k) * ZMod.stdAddChar (-((2 * (j.val : ZMod (2 ^ (m + 1)))) * k)) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      rw [hchar, mul_assoc]
    rw [hsplit]; simp_rw [stdAddChar_two_mul_eq]
    have ihE := congr_fun
      (cooleyTukey_eq_dft m (fun j : ZMod (2 ^ m) ↦ f (2 * (j.val : ZMod (2 ^ (m + 1))))))
      (k.val : ZMod (2 ^ m))
    have ihO := congr_fun
      (cooleyTukey_eq_dft m (fun j : ZMod (2 ^ m) ↦ f (2 * (j.val : ZMod (2 ^ (m + 1))) + 1)))
      (k.val : ZMod (2 ^ m))
    simp only [ZMod.dft_apply, smul_eq_mul] at ihE ihO
    rw [ihE, ihO]
    by_cases hlt : k.val < 2 ^ m
    · rw [ite_eq_left hlt, ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]
    · rw [ite_eq_right hlt]
      have hk_lt : k.val < 2 * 2 ^ m := by simpa [pow_succ'] using ZMod.val_lt k
      have hsub_lt : k.val - 2 ^ m < 2 ^ m := by omega
      have hdecomp : k.val = (k.val - 2 ^ m) + 2 ^ m := by omega
      have hcast_eq : (k.val : ZMod (2 ^ m)) = ((k.val - 2 ^ m : ℕ) : ZMod (2 ^ m)) := by
        conv_lhs => rw [hdecomp]
        rw [Nat.cast_add, ZMod.natCast_self, add_zero]
      rw [hcast_eq, ZMod.val_natCast_of_lt hsub_lt]
      have hk_eq : k = (((k.val - 2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) + ((2 ^ m : ℕ) :
          ZMod (2 ^ (m + 1)))) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val k, hdecomp]
        push_cast; rfl
      have hhalf : ZMod.stdAddChar (-((2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))) = (-1 : ℂ) := by
        have hcoe : (-((2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))) =
            (((-(2 ^ m : ℤ)) : ℤ) : ZMod (2 ^ (m + 1))) := by push_cast; rfl
        rw [hcoe, ZMod.stdAddChar_coe]
        have hexp : 2 * (Real.pi : ℂ) * Complex.I * (((-(2 ^ m : ℤ)) : ℤ) : ℂ) /
            ((2 ^ (m + 1) : ℕ) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
          push_cast; rw [pow_succ' (2 : ℂ) m]; field_simp
        rw [hexp, Complex.exp_neg_pi_mul_I]
      have hw : ZMod.stdAddChar (-k) =
          -ZMod.stdAddChar (-((k.val - 2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))) := by
        conv_lhs => rw [hk_eq, neg_add, AddChar.map_add_eq_mul, mul_comm, hhalf]
        ring
      rw [hw]; ring

/-- Butterfly elementary operation counter for `cooleyTukey m`: `T(0) = 0`,
`T(m + 1) = 2 * T(m) + 3 * 2 ^ m` (counting 1 multiplication, 1 addition, and 1 subtraction per
butterfly pair). -/
def cooleyTukeyOps : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * cooleyTukeyOps m + 3 * 2 ^ m

/-- Exact closed form `cooleyTukeyOps m = 3 * m * 2 ^ (m - 1)`. -/
theorem cooleyTukeyOps_eq : ∀ m : ℕ, cooleyTukeyOps m = 3 * m * 2 ^ (m - 1)
  | 0 => rfl
  | m + 1 => by
    rw [cooleyTukeyOps, cooleyTukeyOps_eq m]
    cases m with
    | zero => norm_num
    | succ k => simp only [Nat.add_one_sub_one]; rw [pow_succ' 2 k]; ring

/-- Doubled operation count identity `2 * cooleyTukeyOps m = 3 * m * 2 ^ m`. -/
theorem two_mul_cooleyTukeyOps (m : ℕ) : 2 * cooleyTukeyOps m = 3 * m * 2 ^ m := by
  rw [cooleyTukeyOps_eq]
  cases m with
  | zero => simp
  | succ k => simp only [Nat.add_one_sub_one]; rw [pow_succ' 2 k]; ring

/-- Upper bound `cooleyTukeyOps m ≤ 3 * m * 2 ^ m`. -/
theorem cooleyTukeyOps_le (m : ℕ) : cooleyTukeyOps m ≤ 3 * m * 2 ^ m := by
  have h := two_mul_cooleyTukeyOps m; omega

/-- Chirp factor `exp (i * π * z^2 / M)` used in Bluestein's algorithm. -/
noncomputable def bluesteinChirp (M : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (Complex.I * Real.pi * (z : ℂ) ^ 2 / (M : ℂ))

theorem bluesteinChirp_def (M : ℕ) :
    bluesteinChirp M = fun (z : ℤ) ↦
      Complex.exp (Complex.I * Real.pi * (z : ℂ) ^ 2 / (M : ℂ)) := by rfl

@[simp, grind =]
theorem bluesteinChirp_apply (M : ℕ) (z : ℤ) :
    bluesteinChirp M z = Complex.exp (Complex.I * Real.pi * (z : ℂ) ^ 2 / (M : ℂ)) := by rfl

/-- Signed residue representative in `[-(L - M), M - 1]` for Bluestein's cyclic convolution. -/
def bluesteinSval (M L : ℕ) (r : ZMod L) : ℤ :=
  if r.val < M then (r.val : ℤ) else (r.val : ℤ) - (L : ℤ)

/-- Explicit 1D Bluestein FFT of arbitrary modulus `M ≥ 1` via `cooleyTukey` on
`2 ^ Nat.clog 2 (2 * M)`. -/
noncomputable def bluesteinDft (M : ℕ) (f : ZMod M → ℂ) : ZMod M → ℂ :=
  let m := Nat.clog 2 (2 * M)
  let a : ZMod (2 ^ m) → ℂ := fun j ↦
    if j.val < M then (bluesteinChirp M j.val)⁻¹ * f (j.val : ZMod M) else 0
  let b : ZMod (2 ^ m) → ℂ := fun r ↦ bluesteinChirp M (bluesteinSval M (2 ^ m) r)
  let aHat := cooleyTukey m a
  let bHat := cooleyTukey m b
  let conv : ZMod (2 ^ m) → ℂ := fun r ↦
    (((2 ^ m : ℕ) : ℂ))⁻¹ * cooleyTukey m (fun t ↦ aHat t * bHat t) (-r)
  fun k ↦ (bluesteinChirp M k.val)⁻¹ * conv (k.val : ZMod (2 ^ m))

private lemma dft1d_groupConv {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (groupConv a b) k = ZMod.dft a k * ZMod.dft b k := by
  rw [ZMod.dft_apply]
  simp_rw [groupConv_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ u : ZMod N,
      (∑ x : ZMod N, ZMod.stdAddChar (-(x * k)) * (a u * b (x - u))) =
        (ZMod.stdAddChar (-(u * k)) * a u) * ZMod.dft b k := by
    intro u
    refine (Fintype.sum_equiv (Equiv.addLeft u)
      (fun v ↦ ZMod.stdAddChar (-((u + v) * k)) * (a u * b v))
      (fun x ↦ ZMod.stdAddChar (-(x * k)) * (a u * b (x - u)))
      fun v ↦ by simp [add_sub_cancel_left]).symm.trans ?_
    have hterm : ∀ v : ZMod N,
        ZMod.stdAddChar (-((u + v) * k)) * (a u * b v) =
          (ZMod.stdAddChar (-(u * k)) * a u) * (ZMod.stdAddChar (-(v * k)) * b v) := by
      intro v
      have hch : ZMod.stdAddChar (-((u + v) * k)) =
          ZMod.stdAddChar (-(u * k)) * ZMod.stdAddChar (-(v * k)) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      rw [hch]; ring
    simp_rw [hterm, ← Finset.mul_sum, ZMod.dft_apply, smul_eq_mul]
  simp_rw [hinner, ← Finset.sum_mul, ZMod.dft_apply, smul_eq_mul]

/-- Correctness of Bluestein's 1D FFT: `bluesteinDft M f = ZMod.dft f` for all `M ≥ 1`. -/
theorem bluesteinDft_eq_dft (M : ℕ) [NeZero M] (f : ZMod M → ℂ) :
    bluesteinDft M f = ZMod.dft f := by
  classical
  ext k
  dsimp only [bluesteinDft]
  let m := Nat.clog 2 (2 * M)
  let L := 2 ^ m
  have hL : 2 * M ≤ L := Nat.le_pow_clog (by norm_num) (2 * M)
  have hML : M ≤ L := le_trans (Nat.le_mul_of_pos_left M (by norm_num)) hL
  let a : ZMod L → ℂ := fun j ↦
    if j.val < M then (bluesteinChirp M j.val)⁻¹ * f (j.val : ZMod M) else 0
  let b : ZMod L → ℂ := fun r ↦ bluesteinChirp M (bluesteinSval M L r)
  have hconv : (fun r : ZMod L ↦ (L : ℂ)⁻¹ *
      cooleyTukey m (fun t ↦ cooleyTukey m a t * cooleyTukey m b t) (-r)) = groupConv a b := by
    ext r
    have heq := cooleyTukey_eq_dft m
    rw [heq a, heq b, heq (fun t ↦ ZMod.dft a t * ZMod.dft b t)]
    have hinv : (L : ℂ)⁻¹ * ZMod.dft (fun t ↦ ZMod.dft a t * ZMod.dft b t) (-r) =
        ZMod.dft.symm (fun t ↦ ZMod.dft a t * ZMod.dft b t) r := by
      rw [ZMod.invDFT_apply', smul_eq_mul]
    rw [hinv]
    have hdft_gc : (fun t ↦ ZMod.dft a t * ZMod.dft b t) = ZMod.dft (groupConv a b) := by
      ext t; exact (dft1d_groupConv a b t).symm
    rw [hdft_gc, ZMod.dft.symm_apply_apply]
  have hconv_k := congr_fun hconv (k.val : ZMod L)
  change (bluesteinChirp M k.val)⁻¹ *
      (((L : ℂ))⁻¹ * cooleyTukey m (fun t ↦ cooleyTukey m a t * cooleyTukey m b t)
        (-(k.val : ZMod L))) = ZMod.dft f k
  rw [hconv_k, groupConv_apply]
  let ι : ZMod M → ZMod L := fun j ↦ (j.val : ZMod L)
  have hι_inj : Function.Injective ι := fun j₁ j₂ heq ↦ by
    have h1 := ZMod.val_natCast_of_lt ((ZMod.val_lt j₁).trans_le hML)
    have h2 := ZMod.val_natCast_of_lt ((ZMod.val_lt j₂).trans_le hML)
    have hv : j₁.val = j₂.val := by rw [← h1, ← h2]; exact congr_arg ZMod.val heq
    rw [← ZMod.natCast_zmod_val j₁, ← ZMod.natCast_zmod_val j₂, hv]
  have hsum :
      (∑ j' : ZMod L, a j' * b ((k.val : ZMod L) - j')) =
        ∑ j : ZMod M, a (ι j) * b ((k.val : ZMod L) - ι j) := by
    rw [← Fintype.sum_subset (s := Finset.univ.image ι) (fun x hx ↦ ?_)]
    · exact Finset.sum_image fun j₁ _ j₂ _ h ↦ hι_inj h
    · by_contra hmem
      have hlt : x.val < M := by
        by_contra hnot; apply hx; simp [a, ite_eq_right hnot]
      apply hmem
      refine Finset.mem_image.2 ⟨(x.val : ZMod M), Finset.mem_univ _, ?_⟩
      change ((x.val : ZMod M).val : ZMod L) = x
      rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]
  rw [hsum, Finset.mul_sum, ZMod.dft_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_lt : (ι j).val < M := by
    change (j.val : ZMod L).val < M
    rw [ZMod.val_natCast_of_lt ((ZMod.val_lt j).trans_le hML)]
    exact ZMod.val_lt j
  have ha_val : a (ι j) = (bluesteinChirp M j.val)⁻¹ * f j := by
    change (if (ι j).val < M then (bluesteinChirp M (ι j).val)⁻¹ * f ((ι j).val : ZMod M) else 0) =
      _
    rw [ite_eq_left hj_lt]
    have hval : (ι j).val = j.val := ZMod.val_natCast_of_lt ((ZMod.val_lt j).trans_le hML)
    rw [hval, ZMod.natCast_zmod_val]
  have hsval : bluesteinSval M L ((k.val : ZMod L) - ι j) = (k.val : ℤ) - (j.val : ℤ) := by
    change bluesteinSval M L ((k.val : ZMod L) - (j.val : ZMod L)) = (k.val : ℤ) - (j.val : ℤ)
    by_cases hjk : j.val ≤ k.val
    · have hsub_cast : (k.val : ZMod L) - (j.val : ZMod L) = ((k.val - j.val : ℕ) : ZMod L) := by
        have hdk : k.val = (k.val - j.val) + j.val := by omega
        conv_lhs => rw [hdk]
        push_cast; rw [add_sub_cancel_right]
      have hsub_lt : k.val - j.val < M := by have := ZMod.val_lt k; omega
      rw [hsub_cast, bluesteinSval, ZMod.val_natCast_of_lt (hsub_lt.trans_le hML),
        ite_eq_left hsub_lt]
      omega
    · have hkj : k.val < j.val := Nat.lt_of_not_le hjk
      have hpos : k.val + L - j.val < L := by have := ZMod.val_lt j; omega
      have hgeM : M ≤ k.val + L - j.val := by have := ZMod.val_lt j; omega
      have hsub_cast : (k.val : ZMod L) - (j.val : ZMod L) =
          ((k.val + L - j.val : ℕ) : ZMod L) := by
        have hdecomp : (k.val + L - j.val) + j.val = k.val + L := by omega
        have hmod : ((k.val + L - j.val : ℕ) : ZMod L) + (j.val : ZMod L) = (k.val : ZMod L) := by
          rw [← Nat.cast_add, hdecomp, Nat.cast_add, ZMod.natCast_self, add_zero]
        exact (eq_sub_of_add_eq' (by simpa [add_comm] using hmod)).symm
      rw [hsub_cast, bluesteinSval, ZMod.val_natCast_of_lt hpos, ite_eq_right (not_lt.2 hgeM)]
      omega
  have hb_val : b ((k.val : ZMod L) - ι j) = bluesteinChirp M ((k.val : ℤ) - (j.val : ℤ)) := by
    change bluesteinChirp M (bluesteinSval M L ((k.val : ZMod L) - ι j)) = _; rw [hsval]
  rw [ha_val, hb_val, smul_eq_mul]
  have hchirp :
      (bluesteinChirp M k.val)⁻¹ *
          ((bluesteinChirp M j.val)⁻¹ * bluesteinChirp M ((k.val : ℤ) - (j.val : ℤ))) =
        ZMod.stdAddChar (-(j * k)) := by
    simp only [bluesteinChirp_apply, ← Complex.exp_neg, ← Complex.exp_add]
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    have hneg : -(j * k) = (((-( (j.val : ℤ) * (k.val : ℤ))) : ℤ) : ZMod M) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val j, ← ZMod.natCast_zmod_val k]
      push_cast; ring
    rw [hneg, ZMod.stdAddChar_coe]
    congr 1; push_cast; field_simp; ring
  calc
    (bluesteinChirp M k.val)⁻¹ * (((bluesteinChirp M j.val)⁻¹ * f j) *
        bluesteinChirp M ((k.val : ℤ) - (j.val : ℤ)))
      = ((bluesteinChirp M k.val)⁻¹ *
          ((bluesteinChirp M j.val)⁻¹ * bluesteinChirp M ((k.val : ℤ) - (j.val : ℤ)))) * f j := by
        ring
    _ = ZMod.stdAddChar (-(j * k)) * f j := by rw [hchirp]

/-- Elementary operation counter for `bluesteinDft M`: three Cooley-Tukey transforms of size
`L = 2 ^ Nat.clog 2 (2 * M)`, `L` pointwise products, `L` inverse scalings, and `2 * M` chirp
multiplications. -/
def bluesteinDftOps (M : ℕ) : ℕ :=
  3 * cooleyTukeyOps (Nat.clog 2 (2 * M)) + 2 * 2 ^ Nat.clog 2 (2 * M) + 2 * M

/-- Complexity bound `bluesteinDftOps M ≤ 18 * M * (Nat.clog 2 (2 * M) + 1)` for `M ≥ 1`. -/
theorem bluesteinDftOps_le (M : ℕ) [NeZero M] :
    bluesteinDftOps M ≤ 18 * M * (Nat.clog 2 (2 * M) + 1) := by
  have hM : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  have h2M : 1 < 2 * M := by omega
  set m := Nat.clog 2 (2 * M)
  have hm_pos : 0 < m := Nat.clog_pos (by norm_num) h2M
  have hpred : 2 ^ (m - 1) < 2 * M :=
    Nat.lt_of_not_ge fun h ↦ by
      have hle : m ≤ m - 1 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr h
      omega
  have hpow_le : 2 ^ m ≤ 4 * M := by
    have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, pow_succ']
    omega
  have hct : cooleyTukeyOps m ≤ 6 * M * m := by
    rw [cooleyTukeyOps_eq]
    calc
      3 * m * 2 ^ (m - 1) ≤ 3 * m * (2 * M) := by gcongr
      _ = 6 * M * m := by ring
  rw [bluesteinDftOps]
  calc
    3 * cooleyTukeyOps m + 2 * 2 ^ m + 2 * M
      ≤ 3 * (6 * M * m) + 2 * (4 * M) + 2 * M := by gcongr
    _ = 18 * M * m + 10 * M := by ring
    _ ≤ 18 * M * m + 18 * M := by omega
    _ = 18 * M * (m + 1) := by ring

/-- Axis-by-axis 1D Bluestein FFT along axis `i₀`. -/
noncomputable def fftAxis {d : ℕ} {N : Fin d → ℕ} (i₀ : Fin d)
    (x : (∀ i, ZMod (N i)) → ℂ) (k : ∀ i, ZMod (N i)) : ℂ :=
  bluesteinDft (N i₀) (fun t : ZMod (N i₀) ↦ x (Function.update k i₀ t)) (k i₀)

/-- Axis-by-axis 1D inverse Bluestein FFT along axis `i₀`. -/
noncomputable def invFftAxis {d : ℕ} {N : Fin d → ℕ} (i₀ : Fin d)
    (y : (∀ i, ZMod (N i)) → ℂ) (k : ∀ i, ZMod (N i)) : ℂ :=
  (N i₀ : ℂ)⁻¹ *
    bluesteinDft (N i₀) (fun t : ZMod (N i₀) ↦ y (Function.update k i₀ t)) (-(k i₀))

/-- Exact equality `fftAxis i₀ = dftAxis i₀`. -/
theorem fftAxis_eq_dftAxis {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)] (i₀ : Fin d)
    (x : (∀ i, ZMod (N i)) → ℂ) : fftAxis i₀ x = dftAxis i₀ x := by
  ext k; rw [fftAxis, bluesteinDft_eq_dft, dftAxis_apply]

/-- Exact equality `invFftAxis i₀ = invDftAxis i₀`. -/
theorem invFftAxis_eq_invDftAxis {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)] (i₀ : Fin d)
    (y : (∀ i, ZMod (N i)) → ℂ) : invFftAxis i₀ y = invDftAxis i₀ y := by
  ext k; rw [invFftAxis, bluesteinDft_eq_dft, invDftAxis_apply, ZMod.invDFT_apply', smul_eq_mul]

/-- Multidimensional fast Fourier transform via axis-by-axis Bluestein 1D FFTs. -/
noncomputable def fftMulti {d : ℕ} {N : Fin d → ℕ}
    (x : (∀ i, ZMod (N i)) → ℂ) : (∀ i, ZMod (N i)) → ℂ :=
  (List.finRange d).foldl (fun acc i ↦ fftAxis i acc) x

/-- Multidimensional inverse fast Fourier transform via axis-by-axis inverse Bluestein FFTs. -/
noncomputable def invFftMulti {d : ℕ} {N : Fin d → ℕ}
    (y : (∀ i, ZMod (N i)) → ℂ) : (∀ i, ZMod (N i)) → ℂ :=
  (List.finRange d).foldl (fun acc i ↦ invFftAxis i acc) y

/-- Exact correctness of `fftMulti`: `fftMulti x = dftMulti x`. -/
theorem fftMulti_eq_dftMulti {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (x : (∀ i, ZMod (N i)) → ℂ) : fftMulti x = dftMulti x := by
  rw [fftMulti, dftMulti_eq_fold_dftAxis]
  have hfun : (fun acc i ↦ fftAxis (N := N) i acc) = (fun acc i ↦ dftAxis (N := N) i acc) := by
    funext acc i; exact fftAxis_eq_dftAxis i acc
  rw [hfun]

/-- Exact correctness of `invFftMulti`: `invFftMulti y = invDftMulti y`. -/
theorem invFftMulti_eq_invDftMulti {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (y : (∀ i, ZMod (N i)) → ℂ) : invFftMulti y = invDftMulti y := by
  rw [invFftMulti, invDftMulti_eq_fold_invDftAxis]
  have hfun :
      (fun acc i ↦ invFftAxis (N := N) i acc) = (fun acc i ↦ invDftAxis (N := N) i acc) := by
    funext acc i; exact invFftAxis_eq_invDftAxis i acc
  rw [hfun]

/-- Total elementary operation count of `fftMulti` on `∀ i : Fin d, ZMod (N i)`. -/
def fftMultiOps {d : ℕ} (N : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, N j) * bluesteinDftOps (N i)

/-- Operation bound `fftMultiOps N ≤ 18 * (∏ i, N i) * ∑ i, (Nat.clog 2 (2 * N i) + 1)`. -/
theorem fftMultiOps_le {d : ℕ} {N : Fin d → ℕ} [∀ i, NeZero (N i)] :
    fftMultiOps N ≤ 18 * (∏ i, N i) * ∑ i, (Nat.clog 2 (2 * N i) + 1) := by
  rw [fftMultiOps, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    (∏ j ∈ Finset.univ.erase i, N j) * bluesteinDftOps (N i)
      ≤ (∏ j ∈ Finset.univ.erase i, N j) * (18 * N i * (Nat.clog 2 (2 * N i) + 1)) := by
        gcongr; exact bluesteinDftOps_le (N i)
    _ = 18 * ((∏ j ∈ Finset.univ.erase i, N j) * N i) * (Nat.clog 2 (2 * N i) + 1) := by ring
    _ = 18 * (∏ j, N j) * (Nat.clog 2 (2 * N i) + 1) := by
        rw [Finset.prod_erase_mul Finset.univ N (Finset.mem_univ i)]

/-- Operation count for zero-padded `d`-dimensional tensor convolution via `fftMulti` and
`invFftMulti` (two forward FFTs, `|G|` Hadamard products, one inverse FFT, `|G|` scalings). -/
def tensorConvFftOps {d : ℕ} (MA MB : Fin d → ℕ) : ℕ :=
  3 * fftMultiOps (fun i ↦ MA i + MB i) + 2 * (∏ i, (MA i + MB i))

/-- **Multidimensional Polynomial / Tensor Convolution Theorem via FFT**: when `N i = MA i + MB i`
with `[∀ i, NeZero (N i)]`, `tensorConv A B` is computed by `invFftMulti (fftMulti (zeroPad N A) *
fftMulti (zeroPad N B))` in `O((∏ i, N i) * ∑ i, (log (N i) + 1))` elementary operations. -/
theorem tensorConv_fft_theorem {d : ℕ} {MA MB N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (hN : ∀ i, N i = MA i + MB i)
    (A : (∀ i, Fin (MA i)) → ℂ) (B : (∀ i, Fin (MB i)) → ℂ) :
    (∀ n : (∀ i, Fin (MA i + MB i)),
      tensorConv A B n =
        invFftMulti (fun k ↦ fftMulti (zeroPad N A) k * fftMulti (zeroPad N B) k)
          (fun i ↦ ((n i).val : ZMod (N i)))) ∧
      tensorConvFftOps MA MB ≤
        54 * (∏ i, N i) * ∑ i, (Nat.clog 2 (2 * N i) + 1) + 2 * (∏ i, N i) := by
  have hNeq : (fun i ↦ MA i + MB i) = N := funext fun i ↦ (hN i).symm
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [invFftMulti_eq_invDftMulti, fftMulti_eq_dftMulti, fftMulti_eq_dftMulti]
    exact tensorConv_eq_invDftMulti_zeroPad hN A B n
  · rw [tensorConvFftOps, hNeq]
    calc
      3 * fftMultiOps N + 2 * ∏ i, N i
        ≤ 3 * (18 * (∏ i, N i) * ∑ i, (Nat.clog 2 (2 * N i) + 1)) + 2 * ∏ i, N i := by
          gcongr; exact fftMultiOps_le
      _ = 54 * (∏ i, N i) * ∑ i, (Nat.clog 2 (2 * N i) + 1) + 2 * ∏ i, N i := by ring

end FastFourierTransform

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- Concrete witness for Cooley-Tukey FFT on `ZMod (2 ^ 3) = ZMod 8` with a non-constant signal
and exact operation count `cooleyTukeyOps 3 = 36`. -/
theorem cooleyTukey_fin8_witness :
    let f : ZMod (2 ^ 3) → ℂ := fun j ↦ (j.val : ℂ) + 1
    cooleyTukey 3 f = ZMod.dft f ∧
      cooleyTukey 3 f 0 = 36 ∧
      cooleyTukeyOps 3 = 36 := by
  intro f
  refine ⟨cooleyTukey_eq_dft 3 f, ?_, by decide⟩
  rw [cooleyTukey_eq_dft, ZMod.dft_apply_zero]
  change ∑ j : Fin 8, ((j.val : ℂ) + 1) = 36
  rw [Fin.sum_univ_eight]
  norm_num

/-- Concrete witness for Bluestein 1D FFT on non-power-of-two modulus `M = 3`. -/
theorem bluesteinDft_fin3_witness :
    let f : ZMod 3 → ℂ := fun j ↦ if j = 0 then 2 else if j = 1 then 5 else 1
    bluesteinDft 3 f = ZMod.dft f ∧
      bluesteinDft 3 f 0 = 8 ∧
      bluesteinDftOps 3 ≤ 18 * 3 * (Nat.clog 2 (2 * 3) + 1) := by
  intro f
  refine ⟨bluesteinDft_eq_dft 3 f, ?_, bluesteinDftOps_le 3⟩
  rw [bluesteinDft_eq_dft, ZMod.dft_apply_zero]
  have h3 : (∑ j : ZMod 3, f j) = f 0 + f 1 + f 2 := Fin.sum_univ_three (fun j : ZMod 3 ↦ f j)
  rw [h3]
  simp only [f, ite_eq_left rfl, ite_eq_right (by decide : (1 : ZMod 3) ≠ 0),
    ite_eq_right (by decide : (2 : ZMod 3) ≠ 0), ite_eq_right (by decide : (2 : ZMod 3) ≠ 1)]
  norm_num

/-- Concrete 2D witness for `tensorConv`, `fftMulti`, `invFftMulti`, and
`oberst_convolution_theorem` on non-power-of-two shape `N = (3, 3)` (`MA = (2, 1)`, `MB = (1, 2)`).
-/
theorem tensorConv_and_oberst_2d_witness :
    let MA : Fin 2 → ℕ := fun i ↦ match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1
    let MB : Fin 2 → ℕ := fun i ↦ match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2
    let N : Fin 2 → ℕ := fun _ ↦ 3
    let A : (∀ i, Fin (MA i)) → ℂ := fun a ↦ if (a 0).val = 0 then 2 else 3
    let B : (∀ i, Fin (MB i)) → ℂ := fun b ↦ if (b 1).val = 0 then 5 else 7
    let n : ∀ i, Fin (MA i + MB i) := fun i ↦
      match i with
      | ⟨0, _⟩ => ⟨1, Nat.one_lt_succ_succ 1⟩
      | ⟨1, _⟩ => ⟨1, Nat.one_lt_succ_succ 1⟩
    tensorConv A B n = 21 ∧
      tensorConv A B n =
        invFftMulti (N := N)
          (fun k ↦ fftMulti (N := N) (zeroPad N A) k *
            fftMulti (N := N) (zeroPad N B) k)
          (fun i ↦ ((n i).val : ZMod (N i))) ∧
      oberstConvOps N = 288 := by
  intro MA MB N A B n
  have hN : ∀ i : Fin 2, N i = MA i + MB i := fun i ↦ by fin_cases i <;> rfl
  refine ⟨?_, (tensorConv_fft_theorem hN A B).1 n, by decide⟩
  rw [tensorConv_apply]
  let a₁ : ∀ i, Fin (MA i) := fun i ↦
    match i with | ⟨0, _⟩ => ⟨1, Nat.one_lt_succ_succ 0⟩ | ⟨1, _⟩ => ⟨0, Nat.zero_lt_one⟩
  let b₁ : ∀ i, Fin (MB i) := fun i ↦
    match i with | ⟨0, _⟩ => ⟨0, Nat.zero_lt_one⟩ | ⟨1, _⟩ => ⟨1, Nat.one_lt_succ_succ 0⟩
  have ha_uniq : ∀ (a : ∀ i, Fin (MA i)) (b : ∀ i, Fin (MB i)),
      (∀ i, (a i).val + (b i).val = (n i).val) ↔ a = a₁ ∧ b = b₁ := by
    intro a b
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1
      have ha0 := (a 0).isLt; have ha1 := (a 1).isLt
      have hb0 := (b 0).isLt; have hb1 := (b 1).isLt
      simp [n, MA, MB] at h0 h1 ha0 ha1 hb0 hb1
      constructor
      · ext i; fin_cases i <;> simp [a₁]; omega
      · ext i; fin_cases i <;> simp [b₁]; omega
    · rintro ⟨rfl, rfl⟩ i; fin_cases i <;> rfl
  have hrew : ∀ a : ∀ i, Fin (MA i),
      (∑ b : ∀ i, Fin (MB i),
        if (∀ i, (a i).val + (b i).val = (n i).val) then A a * B b else 0) =
        if a = a₁ then A a₁ * B b₁ else 0 := by
    intro a; simp_rw [ha_uniq a]
    by_cases ha : a = a₁
    · subst ha; simp
    · simp [ha]
  simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
  norm_num [A, B, a₁, b₁]

end Witnesses

end Papers.arxiv_2502_00434
