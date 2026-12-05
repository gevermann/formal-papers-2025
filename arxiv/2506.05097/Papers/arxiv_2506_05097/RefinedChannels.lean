module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Patra, Bihalan Bhattacharya, "A
   study on Heisenberg-Weyl linear maps", arXiv:2506.05097 (v1),
   https://arxiv.org/abs/2506.05097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05097.Channels

/-!
# Paired-Direction Refinements and Prime-Dimension Ray Partitions

Formalizes the odd-dimension paired-direction refinement $\Psi$ (`\label{GGP}`, Section 4.1,
lines 866–894) and the prime-dimension disjoint ray partition of $\{0, \dots, d-1\}^2 \setminus
\{(0, 0)\}$ (Section 2, lines 125–127, and Section 4.1, lines 836–843) of `arXiv:2506.05097v1`,
publicly re-exporting `Papers.arxiv_2506_05097.Channels`.

## Main declarations

* `Papers.arxiv_2506_05097.hwPairedDirectionTerm`,
  `Papers.arxiv_2506_05097.hwRefinedPauliMap`,
  `Papers.arxiv_2506_05097.sum_hwPairedDirectionTerm`,
  `Papers.arxiv_2506_05097.hwPairedDirectionTerm_comm`,
  `Papers.arxiv_2506_05097.hwRefinedPauliMap_const_eq`,
  `Papers.arxiv_2506_05097.isQuantumChannel_normalized_hwPairedDirectionTerm`: Eq. `\label{GGP}`
  refinement, commutativity, and Kraus quantum-channel proof.
* `Papers.arxiv_2506_05097.hwRayIndices`,
  `Papers.arxiv_2506_05097.card_hwRayIndices_of_prime`,
  `Papers.arxiv_2506_05097.pairwise_disjoint_hwRayIndices_of_prime`,
  `Papers.arxiv_2506_05097.biUnion_hwRayIndices_of_prime`,
  `Papers.arxiv_2506_05097.pairwise_commute_weylOp_hwRayIndices`,
  `Papers.arxiv_2506_05097.pairwise_commute_hwObservable_hwRayIndices`: prime-dimension
  disjoint ray partition and pairwise commutativity along each ray.

## Source correspondence

* `HW_observables.tex` (`arXiv:2506.05097v1`), Section 2
  (lines 125–127) and Section 4.1 (lines 836–843, 866–894).
-/

public section

namespace Papers.arxiv_2506_05097

open scoped Matrix ComplexOrder

/-! ### Paired-direction refinement $\Psi$ (Section 4.1, Eq. `\label{GGP}`, lines 866–894) -/

/-- Paired-direction component $\mathbf{U}_\alpha^{(i)}(X) = \tilde{\Phi}_{(i+1) k_\alpha,
(i+1) l_\alpha}(X)$ for $i \in \mathrm{Fin}((d - 1) / 2)$ (Section 4.1, lines 872–879). -/
noncomputable def hwPairedDirectionTerm (d : ℕ) [NeZero d] (χ : ℂ)
    (α : Fin (d + 1)) (i : Fin ((d - 1) / 2)) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  pairedHWMap d χ (((i.val + 1 : ℕ) : ℤ) * (hwDirectionPair d α).1)
    (((i.val + 1 : ℕ) : ℤ) * (hwDirectionPair d α).2)

theorem hwPairedDirectionTerm_def (d : ℕ) [NeZero d] (χ : ℂ)
    (α : Fin (d + 1)) (i : Fin ((d - 1) / 2)) :
    hwPairedDirectionTerm d χ α i =
      pairedHWMap d χ (((i.val + 1 : ℕ) : ℤ) * (hwDirectionPair d α).1)
        (((i.val + 1 : ℕ) : ℤ) * (hwDirectionPair d α).2) := by rfl

@[simp]
theorem hwPairedDirectionTerm_apply (d : ℕ) [NeZero d] (χ : ℂ)
    (α : Fin (d + 1)) (i : Fin ((d - 1) / 2)) (X : Matrix (Fin d) (Fin d) ℂ) :
    hwPairedDirectionTerm d χ α i X =
      pairedHWMap d χ (((i.val + 1 : ℕ) : ℤ) * (hwDirectionPair d α).1)
        (((i.val + 1 : ℕ) : ℤ) * (hwDirectionPair d α).2) X := by rfl

/-- Refined Heisenberg-Weyl linear map
$\Psi(X) = p_0 \mathcal{I}(X) + \frac{1}{d-1} \sum_{\alpha=1}^{d+1} \sum_{i=1}^{(d-1)/2}
p_\alpha^i \mathbf{U}_\alpha^{(i)}(X)$ (Eq. `\label{GGP}`, line 882). -/
noncomputable def hwRefinedPauliMap (d : ℕ) [NeZero d] (χ : ℂ)
    (p₀ : ℝ) (w : Fin (d + 1) → Fin ((d - 1) / 2) → ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  (p₀ : ℂ) • LinearMap.id +
    (1 / ((d : ℂ) - 1)) •
      ∑ α : Fin (d + 1), ∑ i : Fin ((d - 1) / 2), (w α i : ℂ) • hwPairedDirectionTerm d χ α i

theorem hwRefinedPauliMap_def (d : ℕ) [NeZero d] (χ : ℂ)
    (p₀ : ℝ) (w : Fin (d + 1) → Fin ((d - 1) / 2) → ℝ) :
    hwRefinedPauliMap d χ p₀ w =
      (p₀ : ℂ) • LinearMap.id +
        (1 / ((d : ℂ) - 1)) •
          ∑ α : Fin (d + 1), ∑ i : Fin ((d - 1) / 2),
            (w α i : ℂ) • hwPairedDirectionTerm d χ α i := by rfl

@[simp]
theorem hwRefinedPauliMap_apply (d : ℕ) [NeZero d] (χ : ℂ)
    (p₀ : ℝ) (w : Fin (d + 1) → Fin ((d - 1) / 2) → ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    hwRefinedPauliMap d χ p₀ w X =
      (p₀ : ℂ) • X +
        (1 / ((d : ℂ) - 1)) •
          ∑ α : Fin (d + 1), ∑ i : Fin ((d - 1) / 2),
            (w α i : ℂ) • hwPairedDirectionTerm d χ α i X := by
  simp [hwRefinedPauliMap_def, LinearMap.sum_apply]

/-- Decomposition $\mathbf{U}_\alpha = \sum_{i=1}^{(d-1)/2} \mathbf{U}_\alpha^{(i)}$ of each
direction map for odd dimension $d$ (Section 4.1, lines 872–879). -/
theorem sum_hwPairedDirectionTerm (d : ℕ) [NeZero d] (hodd : Odd d) (χ : ℂ) (α : Fin (d + 1)) :
    ∑ i : Fin ((d - 1) / 2), hwPairedDirectionTerm d χ α i = hwDirectionMap d χ α := by
  rcases hodd with ⟨m, hd_eq⟩; have hm_eq : (d - 1) / 2 = m := by omega
  ext1 X; rw [LinearMap.sum_apply, hwDirectionMap_apply]
  set term : ℕ → Matrix (Fin d) (Fin d) ℂ := fun n ↦
    hwObservable d χ ((n : ℤ) * (hwDirectionPair d α).1) ((n : ℤ) * (hwDirectionPair d α).2) * X *
      hwObservable d χ ((n : ℤ) * (hwDirectionPair d α).1) ((n : ℤ) * (hwDirectionPair d α).2)
  have hsplit : Finset.Ico 1 d = Finset.Ico 1 (m + 1) ∪ Finset.Ico (m + 1) d := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 1 (m + 1)) (Finset.Ico (m + 1) d) := by
    rw [Finset.disjoint_left]; intro n hn₁ hn₂
    have := Finset.mem_Ico.mp hn₁; have := Finset.mem_Ico.mp hn₂; omega
  have hleft : ∑ n ∈ Finset.Ico 1 (m + 1), term n =
      ∑ i : Fin ((d - 1) / 2), term (i.val + 1) := by
    symm; refine Finset.sum_nbij (fun i : Fin ((d - 1) / 2) ↦ i.val + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i _; have hi := i.isLt; exact Finset.mem_Ico.mpr (by omega)
    · intro i₁ _ i₂ _ heq; dsimp only at heq; exact Fin.ext (by omega)
    · intro n hn; have hn' := Finset.mem_Ico.mp hn
      exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  have hright : ∑ n ∈ Finset.Ico (m + 1) d, term n =
      ∑ i : Fin ((d - 1) / 2), term (d - (i.val + 1)) := by
    symm; refine Finset.sum_nbij (fun i : Fin ((d - 1) / 2) ↦ d - (i.val + 1))
      ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i _; have hi := i.isLt; exact Finset.mem_Ico.mpr (by omega)
    · intro i₁ _ i₂ _ heq
      dsimp only at heq; have hi₁ := i₁.isLt; have hi₂ := i₂.isLt; exact Fin.ext (by omega)
    · intro n hn; have hn' := Finset.mem_Ico.mp hn
      exact ⟨⟨d - 1 - n, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  rw [hsplit, Finset.sum_union hdisj, hleft, hright, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hwPairedDirectionTerm_apply, pairedHWMap_apply]; congr 1; symm
  have hi_le : i.val + 1 ≤ d := by have hi := i.isLt; omega
  exact hwObservable_sandwich_congr d χ
    ⟨(hwDirectionPair d α).1, by rw [Int.ofNat_sub hi_le]; ring⟩
    ⟨(hwDirectionPair d α).2, by rw [Int.ofNat_sub hi_le]; ring⟩ X

/-- Pairwise commutativity of the paired-direction maps $\mathbf{U}_\gamma^{(m)}$ and
$\mathbf{U}_{\gamma'}^{(n)}$ (Section 4.1, lines 885–889, slightly generalized to arbitrary
directions $\gamma, \gamma'$). -/
theorem hwPairedDirectionTerm_comm (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ)
    (γ γ' : Fin (d + 1)) (m n : Fin ((d - 1) / 2)) :
    (hwPairedDirectionTerm d χ γ m).comp (hwPairedDirectionTerm d χ γ' n) =
      (hwPairedDirectionTerm d χ γ' n).comp (hwPairedDirectionTerm d χ γ m) :=
  pairedHWMap_comm d hχ _ _ _ _

/-- Specialization of the refined map $\Psi$ (`\label{GGP}`) to the generalized Pauli channel
$\Lambda$ (`\label{GP}`) when $p_\alpha^i = p_\alpha$ for every $i$ (Section 4.1,
lines 892–893). -/
theorem hwRefinedPauliMap_const_eq (d : ℕ) [NeZero d] (hodd : Odd d) (χ : ℂ)
    (p₀ : ℝ) (p : Fin (d + 1) → ℝ) (w : Fin (d + 1) → Fin ((d - 1) / 2) → ℝ)
    (hw : ∀ α i, w α i = p α) :
    hwRefinedPauliMap d χ p₀ w = hwGeneralizedPauliChannel d χ p₀ p := by
  rw [hwRefinedPauliMap_def, hwGeneralizedPauliChannel_def]; congr 2
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp_rw [hw α, ← Finset.smul_sum, sum_hwPairedDirectionTerm d hodd χ α]

/-- Each normalized paired-direction map $\frac{1}{2} \mathbf{U}_\alpha^{(i)}$ is a quantum
channel (Section 4.1, lines 872–883). -/
theorem isQuantumChannel_normalized_hwPairedDirectionTerm (d : ℕ) [NeZero d] {χ : ℂ}
    (hχ : IsHWPhase χ) (α : Fin (d + 1)) (i : Fin ((d - 1) / 2)) :
    Matrix.IsQuantumChannel ((1 / 2 : ℂ) • hwPairedDirectionTerm d χ α i) := by
  set k : ℤ := ((i.val + 1 : ℕ) : ℤ) * (hwDirectionPair d α).1
  set l : ℤ := ((i.val + 1 : ℕ) : ℤ) * (hwDirectionPair d α).2
  let c : ℝ := 1 / Real.sqrt 2
  have hc_sq : (c : ℂ) * (c : ℂ) = 1 / 2 := by
    have hr : c * c = 1 / 2 := by
      dsimp only [c]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    simpa using congrArg Complex.ofReal hr
  let K : Bool → Matrix (Fin d) (Fin d) ℂ := fun b ↦
    if b then (c : ℂ) • hwObservable d χ k l else (c : ℂ) • hwObservable d χ (-k) (-l)
  have heq : (1 / 2 : ℂ) • hwPairedDirectionTerm d χ α i = Matrix.krausChannel K := by
    ext1 X
    rw [LinearMap.smul_apply, hwPairedDirectionTerm_apply, pairedHWMap_apply,
      Matrix.krausChannel_apply, Fintype.sum_bool]
    change (1 / 2 : ℂ) • (hwObservable d χ k l * X * hwObservable d χ k l +
        hwObservable d χ (-k) (-l) * X * hwObservable d χ (-k) (-l)) = _
    simp only [K, ↓reduceIte, Bool.false_eq_true, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, conjTranspose_hwObservable, smul_mul_assoc, mul_smul_comm, smul_smul,
      hc_sq, smul_add]
  rw [heq]; apply Matrix.isQuantumChannel_krausChannel; rw [Fintype.sum_bool]
  simp only [K, ↓reduceIte, Bool.false_eq_true, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, conjTranspose_hwObservable, smul_mul_smul, hc_sq, ← smul_add]
  rw [← sq, ← sq, hwObservable_sq_add_neg_sq d hχ k l, smul_smul]; norm_num

/-! ### Prime-dimension disjoint ray partition (Section 2 and Section 4.1) -/

/-- The $d - 1$ non-identity index pairs $\{(n k_\alpha \bmod d, n l_\alpha \bmod d) :
1 \le n \le d - 1\} \subseteq \mathrm{Fin}\, d \times \mathrm{Fin}\, d$ along the $\alpha$-th
direction ray (Section 2, lines 125–127, and Section 4.1, lines 836–843). -/
def hwRayIndices (d : ℕ) [NeZero d] (α : Fin (d + 1)) : Finset (Fin d × Fin d) :=
  (Finset.Ico 1 d).image fun n ↦
    (⟨(n * (hwDirectionPair d α).1.toNat) % d, Nat.mod_lt _ (NeZero.pos d)⟩,
     ⟨(n * (hwDirectionPair d α).2.toNat) % d, Nat.mod_lt _ (NeZero.pos d)⟩)

theorem hwRayIndices_def (d : ℕ) [NeZero d] (α : Fin (d + 1)) :
    hwRayIndices d α =
      (Finset.Ico 1 d).image fun n ↦
        (⟨(n * (hwDirectionPair d α).1.toNat) % d, Nat.mod_lt _ (NeZero.pos d)⟩,
         ⟨(n * (hwDirectionPair d α).2.toNat) % d, Nat.mod_lt _ (NeZero.pos d)⟩) := by rfl

private lemma hwDirectionPair_fst_natCast (d : ℕ) (α : Fin (d + 1)) :
    ((hwDirectionPair d α).1.toNat : ℤ) = (hwDirectionPair d α).1 := by
  rw [hwDirectionPair_def]; split_ifs <;> simp

private lemma hwDirectionPair_snd_natCast (d : ℕ) (α : Fin (d + 1)) :
    ((hwDirectionPair d α).2.toNat : ℤ) = (hwDirectionPair d α).2 := by
  rw [hwDirectionPair_def]; split_ifs <;> simp

private lemma hwDirectionPair_toNat_one (d : ℕ) (α : Fin (d + 1)) :
    (hwDirectionPair d α).1.toNat = 1 ∨ (hwDirectionPair d α).2.toNat = 1 := by
  rw [hwDirectionPair_def]; split_ifs <;> simp

private lemma not_dvd_hwDirectionPair_det_nat (d : ℕ) [Fact (Nat.Prime d)] {α β : Fin (d + 1)}
    (hαβ : α ≠ β) :
    ¬ ((d : ℤ) ∣ ((hwDirectionPair d α).1.toNat : ℤ) * (hwDirectionPair d β).2.toNat -
        ((hwDirectionPair d α).2.toNat : ℤ) * (hwDirectionPair d β).1.toNat) := by
  rw [hwDirectionPair_fst_natCast, hwDirectionPair_snd_natCast,
    hwDirectionPair_fst_natCast, hwDirectionPair_snd_natCast]
  have hd2 : (2 : ℤ) ≤ d := by exact_mod_cast (Fact.out : Nat.Prime d).two_le
  have hαlt := α.isLt; have hβlt := β.isLt; have hne : α.val ≠ β.val := fun h ↦ hαβ (Fin.ext h)
  intro ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hqne; rcases lt_or_gt_of_ne hqne with hlt | hgt
    · have : q ≤ -1 := by omega
      have : (d : ℤ) * q ≤ -(d : ℤ) := by nlinarith
      rw [hwDirectionPair_def d α, hwDirectionPair_def d β] at hq
      split_ifs at hq <;> (dsimp only at hq; omega)
    · have : 1 ≤ q := by omega
      have : (d : ℤ) ≤ (d : ℤ) * q := by nlinarith
      rw [hwDirectionPair_def d α, hwDirectionPair_def d β] at hq
      split_ifs at hq <;> (dsimp only at hq; omega)
  subst hq0; rw [hwDirectionPair_def d α, hwDirectionPair_def d β] at hq
  split_ifs at hq <;> (dsimp only at hq; omega)

/-- Each ray `hwRayIndices d α` in prime dimension $d$ has exact cardinality $d - 1$. -/
theorem card_hwRayIndices_of_prime (d : ℕ) [Fact (Nat.Prime d)] (α : Fin (d + 1)) :
    (hwRayIndices d α).card = d - 1 := by
  rw [hwRayIndices_def, Finset.card_image_of_injOn, Nat.card_Ico]
  intro n₁ hn₁ n₂ hn₂ heq
  have hn₁' := Finset.mem_Ico.mp hn₁; have hn₂' := Finset.mem_Ico.mp hn₂
  rcases hwDirectionPair_toNat_one d α with h1 | h1
  · have hmod := congrArg (fun p : Fin d × Fin d ↦ p.1.val) heq; dsimp only at hmod
    rwa [h1, mul_one, mul_one, Nat.mod_eq_of_lt hn₁'.2, Nat.mod_eq_of_lt hn₂'.2] at hmod
  · have hmod := congrArg (fun p : Fin d × Fin d ↦ p.2.val) heq; dsimp only at hmod
    rwa [h1, mul_one, mul_one, Nat.mod_eq_of_lt hn₁'.2, Nat.mod_eq_of_lt hn₂'.2] at hmod

/-- In prime dimension $d$, the $d + 1$ direction rays `hwRayIndices d α` are pairwise disjoint. -/
theorem pairwise_disjoint_hwRayIndices_of_prime (d : ℕ) [Fact (Nat.Prime d)] :
    Set.PairwiseDisjoint (Set.univ : Set (Fin (d + 1))) (hwRayIndices d) := by
  intro α _ β _ hαβ; simp only [Function.onFun]; rw [Finset.disjoint_left]
  intro x hxα hxβ; rw [hwRayIndices_def, Finset.mem_image] at hxα hxβ
  rcases hxα with ⟨n₁, hn₁, rfl⟩; rcases hxβ with ⟨n₂, hn₂, heq⟩
  have hn₁' := Finset.mem_Ico.mp hn₁; have hn₂' := Finset.mem_Ico.mp hn₂
  set kα := (hwDirectionPair d α).1.toNat; set lα := (hwDirectionPair d α).2.toNat
  set kβ := (hwDirectionPair d β).1.toNat; set lβ := (hwDirectionPair d β).2.toNat
  have hz1 : ((n₂ : ZMod d) * kβ) = (n₁ : ZMod d) * kα := by
    have hm : (n₂ * kβ) % d = (n₁ * kα) % d := congrArg (fun p : Fin d × Fin d ↦ p.1.val) heq
    exact_mod_cast (by rw [← ZMod.natCast_mod, hm, ZMod.natCast_mod] :
      ((n₂ * kβ : ℕ) : ZMod d) = ((n₁ * kα : ℕ) : ZMod d))
  have hz2 : ((n₂ : ZMod d) * lβ) = (n₁ : ZMod d) * lα := by
    have hm : (n₂ * lβ) % d = (n₁ * lα) % d := congrArg (fun p : Fin d × Fin d ↦ p.2.val) heq
    exact_mod_cast (by rw [← ZMod.natCast_mod, hm, ZMod.natCast_mod] :
      ((n₂ * lβ : ℕ) : ZMod d) = ((n₁ * lα : ℕ) : ZMod d))
  have hprod : (((n₁ : ℤ) * (n₂ : ℤ) * ((kα : ℤ) * lβ - (lα : ℤ) * kβ) : ℤ) : ZMod d) = 0 := by
    push_cast
    calc
      _ = ((n₁ : ZMod d) * kα) * ((n₂ : ZMod d) * lβ) -
            ((n₁ : ZMod d) * lα) * ((n₂ : ZMod d) * kβ) := by ring
      _ = ((n₂ : ZMod d) * kβ) * ((n₂ : ZMod d) * lβ) -
            ((n₂ : ZMod d) * lβ) * ((n₂ : ZMod d) * kβ) := by rw [← hz1, ← hz2]
      _ = 0 := by ring
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hprod with ⟨q, hq⟩
  have hdvd : d ∣ n₁ * (n₂ * ((kα : ℤ) * lβ - (lα : ℤ) * kβ).natAbs) :=
    ⟨q.natAbs, by simpa [Int.natAbs_mul, mul_assoc] using congrArg Int.natAbs hq⟩
  have hp : Nat.Prime d := Fact.out
  rcases hp.dvd_mul.mp hdvd with hdn₁ | hd2
  · exact Nat.not_dvd_of_pos_of_lt (by omega) hn₁'.2 hdn₁
  · rcases hp.dvd_mul.mp hd2 with hdn₂ | ⟨q', hq'⟩
    · exact Nat.not_dvd_of_pos_of_lt (by omega) hn₂'.2 hdn₂
    · apply not_dvd_hwDirectionPair_det_nat d hαβ
      rcases Int.natAbs_eq ((kα : ℤ) * lβ - (lα : ℤ) * kβ) with heq' | heq'
      · exact ⟨q', by rw [heq']; exact_mod_cast hq'⟩
      · have hqZ : (((kα : ℤ) * lβ - (lα : ℤ) * kβ).natAbs : ℤ) = (d : ℤ) * q' := by
          exact_mod_cast hq'
        exact ⟨-(q' : ℤ), by linarith⟩

/-- Partition identity in prime dimension $d$ (Section 4.1, lines 836–843): the $d + 1$
disjoint rays `hwRayIndices d α` partition all $d^2 - 1$ non-identity index pairs
$\mathrm{Fin}\, d \times \mathrm{Fin}\, d \setminus \{(0, 0)\}$. -/
theorem biUnion_hwRayIndices_of_prime (d : ℕ) [Fact (Nat.Prime d)] :
    Finset.univ.biUnion (hwRayIndices d) =
      Finset.univ.erase ((0 : Fin d), (0 : Fin d)) := by
  have hd2 : 2 ≤ d := (Fact.out : Nat.Prime d).two_le
  have hsub : Finset.univ.biUnion (hwRayIndices d) ⊆
      Finset.univ.erase ((0 : Fin d), (0 : Fin d)) := by
    intro x hx; rw [Finset.mem_biUnion] at hx; rcases hx with ⟨α, _, hxα⟩
    rw [hwRayIndices_def, Finset.mem_image] at hxα; rcases hxα with ⟨n, hn, rfl⟩
    have hn' := Finset.mem_Ico.mp hn; rw [Finset.mem_erase]
    refine ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩
    rcases hwDirectionPair_toNat_one d α with h1 | h1
    · have hk := congrArg (fun p : Fin d × Fin d ↦ p.1.val) h0
      dsimp only [Fin.val_zero] at hk; rw [h1, mul_one, Nat.mod_eq_of_lt hn'.2] at hk; omega
    · have hl := congrArg (fun p : Fin d × Fin d ↦ p.2.val) h0
      dsimp only [Fin.val_zero] at hl; rw [h1, mul_one, Nat.mod_eq_of_lt hn'.2] at hl; omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_biUnion (fun α _ β _ hαβ ↦
    pairwise_disjoint_hwRayIndices_of_prime d (Set.mem_univ α) (Set.mem_univ β) hαβ)]
  simp_rw [card_hwRayIndices_of_prime]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]
  zify [show 1 ≤ d by omega, show 1 ≤ d * d by nlinarith]; linarith

private lemma weylOp_mod_eq (d : ℕ) [NeZero d] (a b : ℕ) :
    weylOp d ((a % d : ℕ) : ℤ) ((b % d : ℕ) : ℤ) = weylOp d a b := by
  have hS : (shiftUnitary d ^ ((b % d : ℕ) : ℤ) : Matrix.unitaryGroup (Fin d) ℂ) =
      shiftUnitary d ^ (b : ℤ) := by
    rw [zpow_natCast, zpow_natCast]; conv_rhs => rw [← Nat.div_add_mod b d]
    rw [pow_add, pow_mul, shiftUnitary_pow_self, one_pow, one_mul]
  have hP : (phaseUnitary d ^ ((a % d : ℕ) : ℤ) : Matrix.unitaryGroup (Fin d) ℂ) =
      phaseUnitary d ^ (a : ℤ) := by
    rw [zpow_natCast, zpow_natCast]; conv_rhs => rw [← Nat.div_add_mod a d]
    rw [pow_add, pow_mul, phaseUnitary_pow_self, one_pow, one_mul]
  rw [weylOp_def, weylOp_def, hS, hP]

private lemma dvd_mod_sub_self (d a : ℕ) : (d : ℤ) ∣ ((a % d : ℕ) : ℤ) - (a : ℤ) := by
  refine ⟨-((a / d : ℕ) : ℤ), ?_⟩
  have h : (d : ℤ) * (a / d : ℕ) + (a % d : ℕ) = (a : ℤ) := by exact_mod_cast Nat.div_add_mod a d
  linarith

/-- Along every direction ray `hwRayIndices d α`, the modular Weyl operators
$\{W_{k,l} : (k, l) \in \mathrm{hwRayIndices}\ d\ \alpha\}$ commute pairwise
(Section 2, line 127). -/
theorem pairwise_commute_weylOp_hwRayIndices (d : ℕ) [NeZero d] (α : Fin (d + 1)) :
    Set.Pairwise
      {W | ∃ kl ∈ hwRayIndices d α, W = weylOp d kl.1.val kl.2.val}
      Commute := by
  rintro _ ⟨kl₁, hkl₁, rfl⟩ _ ⟨kl₂, hkl₂, rfl⟩ _
  rw [hwRayIndices_def, Finset.mem_image] at hkl₁ hkl₂
  rcases hkl₁ with ⟨n₁, _, rfl⟩; rcases hkl₂ with ⟨n₂, _, rfl⟩
  dsimp only; rw [weylOp_mod_eq, weylOp_mod_eq]; push_cast
  rw [hwDirectionPair_fst_natCast, hwDirectionPair_snd_natCast]
  exact weylOp_comm_mul_indices d (hwDirectionPair d α).1 (hwDirectionPair d α).2 n₁ n₂

/-- Along every direction ray `hwRayIndices d α`, the modular Heisenberg-Weyl observables
$\{Q_{k,l} : (k, l) \in \mathrm{hwRayIndices}\ d\ \alpha\}$ commute pairwise
(Section 4.1, lines 836–843). -/
theorem pairwise_commute_hwObservable_hwRayIndices (d : ℕ) [NeZero d] (χ : ℂ)
    (α : Fin (d + 1)) :
    Set.Pairwise
      {Q | ∃ kl ∈ hwRayIndices d α, Q = hwObservable d χ kl.1.val kl.2.val}
      Commute := by
  rintro _ ⟨kl₁, hkl₁, rfl⟩ _ ⟨kl₂, hkl₂, rfl⟩ _
  rw [hwRayIndices_def, Finset.mem_image] at hkl₁ hkl₂
  rcases hkl₁ with ⟨n₁, _, rfl⟩; rcases hkl₂ with ⟨n₂, _, rfl⟩; dsimp only
  have hdvd : ∀ m : ℕ,
      (d : ℤ) ∣ (((m * (hwDirectionPair d α).1.toNat) % d : ℕ) : ℤ) -
          (m : ℤ) * (hwDirectionPair d α).1 ∧
        (d : ℤ) ∣ (((m * (hwDirectionPair d α).2.toNat) % d : ℕ) : ℤ) -
          (m : ℤ) * (hwDirectionPair d α).2 := fun m ↦
    ⟨by rw [← hwDirectionPair_fst_natCast]; exact_mod_cast dvd_mod_sub_self d _,
     by rw [← hwDirectionPair_snd_natCast]; exact_mod_cast dvd_mod_sub_self d _⟩
  rcases hwObservable_congr_sign d χ (hdvd n₁).1 (hdvd n₁).2 with ⟨ε₁, _, hQ₁⟩
  rcases hwObservable_congr_sign d χ (hdvd n₂).1 (hdvd n₂).2 with ⟨ε₂, _, hQ₂⟩
  rw [hQ₁, hQ₂]
  exact ((hwObservable_comm_mul_indices d χ (hwDirectionPair d α).1
    (hwDirectionPair d α).2 n₁ n₂).smul_left _).smul_right _

end Papers.arxiv_2506_05097
