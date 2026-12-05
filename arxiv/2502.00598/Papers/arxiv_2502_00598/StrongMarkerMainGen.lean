module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao and Tianhao Wang, "Strong marker
   sets and applications", arXiv:2502.00598 (v1), https://arxiv.org/abs/2502.00598. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00598.SchreierApplicationsCore
public import Papers.arxiv_2502_00598.StrongMarkerMainGenCore
public import Papers.arxiv_2502_00598.StrongMarkerShift

/-!
# General-Generator Clopen Strong Marker Theorems and Edge-Coloring Corollaries

Completes the general-generator clopen strong marker theorems and Schreier edge-coloring
corollaries of `main.tex`, building on
`Papers/arxiv-2502.00598/StrongMarkerShift.lean`,
`Papers/arxiv-2502.00598/StrongMarkerMainGenCore.lean`, and
`Papers/arxiv-2502.00598/SchreierApplicationsCore.lean`:
1. Region-aligned clopen strong marker construction for multiples of standard generators
   (`exists_clopen_strong_marker_multiples_of_region`).
2. Multiples clopen strong marker theorem (`thm_strongZngen_shift`): clopen strong marker theorem on
   $F(2^{\mathbb{Z}^n})$ for arbitrary nonzero multiples $\alpha_{i,j} \mathbf{e}_i$ of standard
   generators.
3. General-generator clopen strong marker theorem (`thm_maingen`): clopen strong marker theorem on
   $F(2^{\mathbb{Z}^n})$ for any finite generating set $S \subseteq \mathbb{Z}^n$ whose elements
   have support size $1$ or $n$.
4. Schreier edge-coloring corollaries (`cor_coloring_gen`, `cor_coloring_dim2`): continuous proper
   $(2|S| + 1)$-edge-colorings of finite-generator Schreier graphs on $F(2^{\mathbb{Z}^n})$ (under
   the support-size $1$ or $n$ hypothesis) and for arbitrary finite $S \subseteq \mathbb{Z}^2$.
5. Concrete non-vacuity witnesses on $F(2^{\mathbb{Z}^2})$.

## Main declarations

- `Arxiv250200598.multiplesReq`,
  `Arxiv250200598.exists_clopen_strong_marker_multiples_of_region`:
  region-aligned clopen $d_0$-separated marker hitting every $(\alpha_{i,j} \mathbf{e}_i)$-line
  inside every region class.
- `Arxiv250200598.thm_strongZngen_shift`:
  clopen strong marker theorem for nonzero multiples of standard generators on
  $F(2^{\mathbb{Z}^n})$.
- `Arxiv250200598.thm_maingen`:
  general-generator clopen strong marker theorem on $F(2^{\mathbb{Z}^n})$.
- `Arxiv250200598.cor_coloring_gen`, `Arxiv250200598.cor_coloring_dim2`:
  continuous proper $(2|S| + 1)$-edge-coloring corollaries for finite-generator Schreier graphs.
- `Arxiv250200598.exists_witness_thm_strongZngen_shift`,
  `Arxiv250200598.exists_witness_thm_maingen`,
  `Arxiv250200598.exists_witness_cor_coloring_dim2`:
  concrete non-vacuity witnesses on $F(2^{\mathbb{Z}^2})$.

## Source correspondence

- `main.tex`:
  - Second `\label{thm:strongZngen}` (lines 642–648):
    `Arxiv250200598.exists_clopen_strong_marker_multiples_of_region`,
    `Arxiv250200598.thm_strongZngen_shift`.
  - `\label{thm:maingen}` (lines 817–885, restated in Introduction lines 122–127):
    `Arxiv250200598.thm_maingen`.
  - Applications corollaries (lines 897–906):
    `Arxiv250200598.cor_coloring_gen`, `Arxiv250200598.cor_coloring_dim2`.

-/

@[expose] public section

namespace Papers.arxiv_2502_00598

open Combinatorics.Grid Descriptive

section RegionAlignedMultiplesMarker

/-- Per-coordinate package cardinality requirement $\max(d_0, D(n, d_0, \alpha_i))$ for building
region-aligned clopen strong markers for multiples of standard generators. -/
def multiplesReq {n : ℕ} (d₀ : ℕ) (m : Fin n → ℕ) (α : (i : Fin n) → Fin (m i) → ℤ)
    (i : Fin n) : ℕ :=
  max d₀ (genMultiDirHeight n d₀ (α i))

/-- Definitional unfolding of `Arxiv250200598.multiplesReq`. -/
lemma multiplesReq_def {n : ℕ} (d₀ : ℕ) (m : Fin n → ℕ) (α : (i : Fin n) → Fin (m i) → ℤ)
    (i : Fin n) :
    multiplesReq d₀ m α i = max d₀ (genMultiDirHeight n d₀ (α i)) := rfl

private lemma mem_shiftRect_iff {n : ℕ} {g : Fin n → ℤ} {Q : GenIntRect n}
    {z : Fin n → ℤ} : z ∈ (shiftRect g Q).toSet ↔ z - g ∈ Q.toSet := by
  constructor <;> intro h k <;> have hk := h k <;> refine ⟨?_, ?_⟩
  · have h1 : Q.lower k + g k ≤ z k := hk.1; dsimp only [Pi.sub_apply]; omega
  · have h2 : z k ≤ Q.upper k + g k := hk.2; dsimp only [Pi.sub_apply]; omega
  · have h1 : Q.lower k ≤ (z - g) k := hk.1
    change Q.lower k + g k ≤ z k; dsimp only [Pi.sub_apply] at h1; omega
  · have h2 : (z - g) k ≤ Q.upper k := hk.2
    change z k ≤ Q.upper k + g k; dsimp only [Pi.sub_apply] at h2; omega

private lemma exists_mul_shift_mem_rect {n : ℕ} {i : Fin n} {Q : GenIntRect n}
    {x : Fin n → ℤ} {a₀ α : ℤ} (hα : α ≠ 0) (hxQ : x + a₀ • stdBasisVec n i ∈ Q.toSet)
    (hcard : α.natAbs ≤ Q.sideCard i) :
    ∃ a : ℤ, x + (a * α) • stdBasisVec n i ∈ Q.toSet := by
  let A : ℤ := (α.natAbs : ℤ)
  have hA_pos : 0 < A := by dsimp only [A]; have := Int.natAbs_pos.mpr hα; omega
  let L : ℤ := Q.lower i; let r : ℤ := (x i - L) % A
  have hr_nn := Int.emod_nonneg (x i - L) (ne_of_gt hA_pos)
  have hr_lt := Int.emod_lt_of_pos (x i - L) hA_pos
  have hQ_cast := Q.natCast_sideCard i
  obtain ⟨a, ha⟩ := Int.natAbs_dvd.mp (⟨-((x i - L) / A), by
    dsimp only [r]; rw [Int.emod_def]; ring⟩ : A ∣ (L + r) - x i)
  refine ⟨a, fun k ↦ ?_⟩
  by_cases hki : k = i
  · subst hki; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one]
    have ha' : a * α = (L + r) - x k := by linarith
    dsimp only [A, L, r] at hr_nn hr_lt ha'; omega
  · simpa [stdBasisVec_ne hki] using hxQ k

private lemma natAbs_le_genMultiDirHeight {n d m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {α : Fin m → ℤ} (hα : ∀ j : Fin m, α j ≠ 0) (j : Fin m) :
    (α j).natAbs ≤ genMultiDirHeight n d α := by
  have hm_ne : m ≠ 0 := by have := j.isLt; omega
  have h1 := natAbs_le_genDirHeight hn hd (hα j)
  have h2 : genDirHeight n d (α j) ≤ genMultiDirHeight n d α := by
    simp only [genMultiDirHeight_def, hm_ne, ↓reduceIte]
    have hsum := Finset.single_le_sum (f := fun j' : Fin m ↦ genDirHeight n d (α j'))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  exact h1.trans h2

private lemma d0_add_one_le_strongShiftD1_multiples {m_dim d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (m : Fin (m_dim + 1) → ℕ) (α : (i : Fin (m_dim + 1)) → Fin (m i) → ℤ) :
    d₀ + 1 ≤ strongShiftD1 (m_dim + 1) (Finset.univ.sup (multiplesReq d₀ m α))
      (Nat.succ_pos m_dim) := by
  have hb_d₀ : d₀ ≤ Finset.univ.sup (multiplesReq d₀ m α) :=
    (le_max_left _ _).trans
      (Finset.le_sup (f := multiplesReq d₀ m α) (Finset.mem_univ (0 : Fin (m_dim + 1))))
  have hb : 1 ≤ Finset.univ.sup (multiplesReq d₀ m α) := hd₀.trans hb_d₀
  have hlt := baseD_lt_strongShiftDSeq (n := m_dim + 1) (by omega) hb 0
  have h256 := twofiveSix_mul_d0_le_strongShiftD1 (n := m_dim + 1)
    (baseD := Finset.univ.sup (multiplesReq d₀ m α)) (Nat.succ_pos m_dim)
  change 256 * strongShiftDSeq (m_dim + 1) (Finset.univ.sup (multiplesReq d₀ m α)) 0 ≤ _ at h256
  omega

private lemma natAbs_le_strongShiftD1_multiples {m_dim d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (m : Fin (m_dim + 1) → ℕ) (α : (i : Fin (m_dim + 1)) → Fin (m i) → ℤ)
    (hα : ∀ (i : Fin (m_dim + 1)) (j : Fin (m i)), α i j ≠ 0)
    (i : Fin (m_dim + 1)) (j : Fin (m i)) :
    (α i j).natAbs ≤ strongShiftD1 (m_dim + 1) (Finset.univ.sup (multiplesReq d₀ m α))
      (Nat.succ_pos m_dim) := by
  have hb_req : multiplesReq d₀ m α i ≤ Finset.univ.sup (multiplesReq d₀ m α) :=
    Finset.le_sup (Finset.mem_univ i)
  have hb : 1 ≤ Finset.univ.sup (multiplesReq d₀ m α) :=
    (hd₀.trans (le_max_left _ _)).trans hb_req
  have h1 := natAbs_le_genMultiDirHeight (by omega : 1 ≤ m_dim + 1) hd₀ (hα i) j
  have h2 : (α i j).natAbs ≤ Finset.univ.sup (multiplesReq d₀ m α) :=
    h1.trans ((le_max_right _ _).trans hb_req)
  have hlt := baseD_lt_strongShiftDSeq (n := m_dim + 1) (by omega) hb 0
  have h256 := twofiveSix_mul_d0_le_strongShiftD1 (n := m_dim + 1)
    (baseD := Finset.univ.sup (multiplesReq d₀ m α)) (Nat.succ_pos m_dim)
  change 256 * strongShiftDSeq (m_dim + 1) (Finset.univ.sup (multiplesReq d₀ m α)) 0 ≤ _ at h256
  omega

/-- Region-aligned clopen strong marker construction for nonzero multiples of standard generators:
given any locally constant shift-equivariant rectangular region map `reg` whose side cardinalities
are `D₁` or `D₁ + 1` (for `D₁ = strongShiftD1 (m_dim + 1) (univ.sup (multiplesReq d₀ m α)) _`),
there exists a clopen $d_0$-orbit-separated set $\tilde{M} \subseteq F(2^{\mathbb{Z}^{m_{\dim}+1}})$
meeting every $(\alpha_{i,j} \mathbf{e}_i)$-line inside every `reg`-class. -/
theorem exists_clopen_strong_marker_multiples_of_region {m_dim d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (m : Fin (m_dim + 1) → ℕ) (α : (i : Fin (m_dim + 1)) → Fin (m i) → ℤ)
    (hα : ∀ (i : Fin (m_dim + 1)) (j : Fin (m i)), α i j ≠ 0)
    (reg : addFreePart Bool (Fin (m_dim + 1) → ℤ) → GenIntRect (m_dim + 1))
    (hreg_lc : IsLocallyConstant reg)
    (hzero : ∀ x, (0 : Fin (m_dim + 1) → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x k,
      (reg x).sideCard k =
        strongShiftD1 (m_dim + 1) (Finset.univ.sup (multiplesReq d₀ m α)) (Nat.succ_pos m_dim) ∨
      (reg x).sideCard k =
        strongShiftD1 (m_dim + 1) (Finset.univ.sup (multiplesReq d₀ m α)) (Nat.succ_pos m_dim) + 1)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g) :
    ∃ M_tilde : Set (addFreePart Bool (Fin (m_dim + 1) → ℤ)),
      IsClopen M_tilde ∧
      (∀ x ∈ M_tilde, ∀ y ∈ M_tilde, x ≠ y → SameOrbit x y → (d₀ : ℕ∞) ≤ orbitDist x y) ∧
      (∀ (i : Fin (m_dim + 1)) (j : Fin (m i)) (z : addFreePart Bool (Fin (m_dim + 1) → ℤ)),
        ∃ g ∈ (reg z).toSet,
          (∃ c : ℤ, g = c • (α i j • stdBasisVec (m_dim + 1) i)) ∧
            freeShift g z ∈ M_tilde) := by
  classical
  let req := multiplesReq d₀ m α
  have hreq : ∀ i : Fin (m_dim + 1), 1 ≤ req i := fun i ↦ hd₀.trans (le_max_left _ _)
  have hb : 1 ≤ Finset.univ.sup req :=
    le_trans (hreq 0) (Finset.le_sup (Finset.mem_univ (0 : Fin (m_dim + 1))))
  let d := strongShiftDSeq (m_dim + 1) (Finset.univ.sup req)
  have hd₀_le_d : ∀ i : Fin (m_dim + 1), d₀ ≤ d i := fun i ↦
    ((le_max_left d₀ _).trans (Finset.le_sup (f := req) (Finset.mem_univ i))).trans
      (baseD_lt_strongShiftDSeq (by omega) hb i).le
  obtain ⟨pkg, hpkg_lc, hcov, hsub, hsep_same, hsep_diff, hcross⟩ :=
    exists_clopen_strong_packages_of_region req hreq reg hreg_lc hside hshift
  let chooseM : Fin (m_dim + 1) → GenIntRect (m_dim + 1) → Finset (Fin (m_dim + 1) → ℤ) :=
    fun i P ↦
      if h : genMultiDirHeight (m_dim + 1) d₀ (α i) ≤ P.sideCard i then
        (lem_1directiongenmultiple_of_sideCard hd₀ (α i) (hα i) i P h).choose
      else ∅
  have hchooseM : ∀ (i : Fin (m_dim + 1)) (P : GenIntRect (m_dim + 1)), req i ≤ P.sideCard i →
      ((chooseM i P : Set (Fin (m_dim + 1) → ℤ)) ⊆ P.toSet) ∧
      (∀ u ∈ chooseM i P, ∀ v ∈ chooseM i P, u ≠ v → d₀ ≤ intLInfDist u v) ∧
      (∀ j : Fin (m i), ∀ z ∈ P.toSet,
        ∃ a : ℤ, z + a • (α i j • stdBasisVec (m_dim + 1) i) ∈ chooseM i P) := fun i P hP ↦ by
    have hP' : genMultiDirHeight (m_dim + 1) d₀ (α i) ≤ P.sideCard i :=
      (le_max_right _ _).trans hP
    have hspec := (lem_1directiongenmultiple_of_sideCard hd₀ (α i) (hα i) i P hP').choose_spec
    rwa [show chooseM i P = (lem_1directiongenmultiple_of_sideCard hd₀ (α i) (hα i) i P hP').choose
      from dite_eq_left hP']
  let basePt : addFreePart Bool (Fin (m_dim + 1) → ℤ) → addFreePart Bool (Fin (m_dim + 1) → ℤ) :=
    fun x ↦ freeShift (reg x).lower x
  have hbasePt_zero : ∀ x r, (reg (basePt x)).lower r = 0 := fun x r ↦ by
    have hs := (hshift x (reg x).lower (reg x).lower_mem_toSet).1
    change (reg (freeShift (reg x).lower x)).lower r = 0; rw [hs]; simp
  let M_tilde : Set (addFreePart Bool (Fin (m_dim + 1) → ℤ)) :=
    {x | ∃ i : Fin (m_dim + 1), ∃ P ∈ pkg i (basePt x), -(reg x).lower ∈ chooseM i P}
  have hM_clop : IsClopen M_tilde := by
    have hloc : ∀ x₀, ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, (x ∈ M_tilde ↔ x₀ ∈ M_tilde) := fun x₀ ↦ by
      obtain ⟨U₀, hU₀o, hx₀U₀, hU₀⟩ := hreg_lc.exists_open x₀; let l₀ := (reg x₀).lower
      have hpkg_ex : ∀ i : Fin (m_dim + 1), ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U,
          pkg i (freeShift l₀ x) = pkg i (freeShift l₀ x₀) := fun i ↦
        ((hpkg_lc i).comp_continuous (continuous_freeShift l₀)).exists_open x₀
      refine ⟨U₀ ∩ ⋂ i : Fin (m_dim + 1), (hpkg_ex i).choose, hU₀o.inter
          (isOpen_iInter_of_finite fun i ↦ (hpkg_ex i).choose_spec.1),
        ⟨hx₀U₀, Set.mem_iInter.mpr fun i ↦ (hpkg_ex i).choose_spec.2.1⟩, fun x hx ↦ ?_⟩
      have hreg_eq : reg x = reg x₀ := hU₀ x hx.1
      have hpkg_eq : ∀ i, pkg i (basePt x) = pkg i (basePt x₀) := fun i ↦ by
        dsimp only [basePt]; rw [hreg_eq]
        exact (hpkg_ex i).choose_spec.2.2 x (Set.mem_iInter.mp hx.2 i)
      simp only [M_tilde, Set.mem_ofPred_eq, hreg_eq, hpkg_eq]
    exact ⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x₀ hx₀ ↦
        let ⟨U, hUo, hx₀U, hU⟩ := hloc x₀
        ⟨U, fun x hx hxM ↦ hx₀ ((hU x hx).mp hxM), hUo, hx₀U⟩),
      isOpen_iff_forall_mem_open.mpr fun x₀ hx₀ ↦
        let ⟨U, hUo, hx₀U, hU⟩ := hloc x₀; ⟨U, fun x hx ↦ (hU x hx).mpr hx₀, hUo, hx₀U⟩⟩
  have hM_sep : ∀ x ∈ M_tilde, ∀ y ∈ M_tilde, x ≠ y → SameOrbit x y →
      (d₀ : ℕ∞) ≤ orbitDist x y := by
    intro x hx y hy hxy ⟨g, hgx⟩
    obtain ⟨i, P, hP, huP⟩ := hx; obtain ⟨j, Q, hQ, hvQ⟩ := hy
    have hP_sub := hsub i (basePt x) (hbasePt_zero x) P hP
    have hQ_sub := hsub j (basePt y) (hbasePt_zero y) Q hQ
    have hu_mem := (hchooseM i P hP_sub.2.1).1 huP
    have hv_mem := (hchooseM j Q hQ_sub.2.1).1 hvQ
    let g' : Fin (m_dim + 1) → ℤ := g + (reg y).lower - (reg x).lower
    have hbase_shift : freeShift g' (basePt x) = basePt y := by
      dsimp only [basePt, g']; rw [← hgx, ← freeShift_add, ← freeShift_add]
      congr 1; ext k; simp; ring
    by_cases hg'0 : g' = 0
    · have hbase_eq : basePt x = basePt y := by rw [← hbase_shift, hg'0, freeShift_zero]
      have hxy_shift : freeShift (-(reg y).lower - -(reg x).lower) x = y := by
        have hreg_y : (reg (freeShift g x)).lower = (reg y).lower := by rw [hgx]
        rw [← hgx]; congr 1; ext k; have hk := congr_fun hg'0 k; have hky := congr_fun hreg_y k
        simp only [g', Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hk
        simp only [Pi.sub_apply, Pi.neg_apply]; omega
      have hu_ne_v : -(reg x).lower ≠ -(reg y).lower := fun heq ↦ hxy <| by
        rw [← hxy_shift, heq, sub_self, freeShift_zero]
      have hnorm_eq : intVecSupNorm (-(reg y).lower - -(reg x).lower) =
          intLInfDist (-(reg x).lower) (-(reg y).lower) := by
        rw [intLInfDist_comm, intLInfDist_def, intVecSupNorm_def, intLInfNorm_def]
      rw [← hxy_shift, orbitDist_freeShift_eq, hnorm_eq]
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hsep := hsep_diff i j hij (basePt x) (hbasePt_zero x) P hP Q (hbase_eq ▸ hQ)
        rw [setLInfDist_symm] at hsep
        exact_mod_cast (hd₀_le_d j).trans ((le_setLInfDist_iff.mp hsep) _ hu_mem _ hv_mem)
      · by_cases hPQ : P = Q
        · subst hPQ; exact_mod_cast (hchooseM i P hP_sub.2.1).2.1 _ huP _ hvQ hu_ne_v
        · have hsep := hsep_same i (basePt x) (hbasePt_zero x) P hP Q (hbase_eq ▸ hQ) hPQ
          exact_mod_cast (hd₀_le_d i).trans ((le_setLInfDist_iff.mp hsep) _ hu_mem _ hv_mem)
      · have hsep := hsep_diff j i hji (basePt x) (hbasePt_zero x) Q (hbase_eq ▸ hQ) P hP
        exact_mod_cast (hd₀_le_d i).trans ((le_setLInfDist_iff.mp hsep) _ hu_mem _ hv_mem)
    · rw [← hgx, orbitDist_freeShift_eq]
      have hdist_eq : intVecSupNorm g = intLInfDist (-(reg x).lower) (-(reg y).lower + g') := by
        simp only [intLInfDist_def, intVecSupNorm_def, intLInfNorm_def]; congr 1; ext k
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, g']
        rw [show -(reg x).lower k - (-(reg y).lower k + (g k + (reg y).lower k -
          (reg x).lower k)) = -g k by ring, Int.natAbs_neg]
      rw [hdist_eq]
      have hvg'_mem : -(reg y).lower + g' ∈ (shiftRect g' Q).toSet :=
        mem_shiftRect_iff.mpr (by simpa using hv_mem)
      have hug'_mem : -(reg x).lower + (-g') ∈ (shiftRect (-g') P).toSet :=
        mem_shiftRect_iff.mpr (by simpa using hu_mem)
      rcases le_total j i with hji | hij
      · have hsep := hcross j i hji (basePt x) (basePt y) (hbasePt_zero x) (hbasePt_zero y)
          g' hbase_shift hg'0 P hP Q hQ
        exact_mod_cast (hd₀_le_d i).trans (le_setLInfDist_iff.mp hsep _ hu_mem _ hvg'_mem)
      · have hfg_neg : freeShift (-g') (basePt y) = basePt x := by
          rw [← hbase_shift, freeShift_neg_add]
        have hsep := hcross i j hij (basePt y) (basePt x) (hbasePt_zero y) (hbasePt_zero x)
          (-g') hfg_neg (neg_ne_zero.mpr hg'0) Q hQ P hP
        have hdist := le_setLInfDist_iff.mp hsep _ hv_mem _ hug'_mem
        have hsym : intLInfDist (-(reg y).lower) (-(reg x).lower + (-g')) =
            intLInfDist (-(reg x).lower) (-(reg y).lower + g') := by
          simp only [intLInfDist_def, intLInfNorm_def]; congr 1; ext k
          simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
          rw [show -(reg y).lower k - (-(reg x).lower k + -(g' k)) =
            -(-(reg x).lower k - (-(reg y).lower k + g' k)) by ring, Int.natAbs_neg]
        rw [hsym] at hdist; exact_mod_cast (hd₀_le_d j).trans hdist
  refine ⟨M_tilde, hM_clop, hM_sep, fun i j z ↦ ?_⟩
  let z_R := basePt z
  have hz_shift := hshift z (reg z).lower (reg z).lower_mem_toSet
  let z₀ : Fin (m_dim + 1) → ℤ := -(reg z).lower
  have hz₀_mem : z₀ ∈ (reg z_R).toSet := fun k ↦ by
    have h0k := hzero z k
    change (reg (freeShift (reg z).lower z)).lower k ≤ z₀ k ∧
      z₀ k ≤ (reg (freeShift (reg z).lower z)).upper k
    rw [hz_shift.1, hz_shift.2]
    dsimp only [z₀, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at h0k ⊢; omega
  obtain ⟨P, hP, a₀, ha₀⟩ := hcov i z_R (hbasePt_zero z) z₀ hz₀_mem
  have hP_sub := hsub i z_R (hbasePt_zero z) P hP
  have hcard_ij : (α i j).natAbs ≤ P.sideCard i :=
    (natAbs_le_genMultiDirHeight (by omega) hd₀ (hα i) j).trans
      ((le_max_right _ _).trans hP_sub.2.1)
  obtain ⟨b₁, hb₁P⟩ := exists_mul_shift_mem_rect (hα i j) ha₀ hcard_ij
  obtain ⟨b₂, hb₂M⟩ := (hchooseM i P hP_sub.2.1).2.2 j _ hb₁P
  let g : Fin (m_dim + 1) → ℤ := (b₁ + b₂) • (α i j • stdBasisVec (m_dim + 1) i)
  let w : Fin (m_dim + 1) → ℤ := z₀ + g
  have hw_eq : w = (z₀ + (b₁ * α i j) • stdBasisVec (m_dim + 1) i) +
      b₂ • (α i j • stdBasisVec (m_dim + 1) i) := by
    ext k; simp only [w, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hw_choose : w ∈ chooseM i P := hw_eq ▸ hb₂M
  have hw_reg : w ∈ (reg z_R).toSet := hP_sub.1 ((hchooseM i P hP_sub.2.1).1 hw_choose)
  have hg_mem : g ∈ (reg z).toSet := fun k ↦ by
    have hwk := hw_reg k
    change (reg (freeShift (reg z).lower z)).lower k ≤ w k ∧
      w k ≤ (reg (freeShift (reg z).lower z)).upper k at hwk
    rw [hz_shift.1, hz_shift.2] at hwk
    simp only [w, z₀, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hwk
    omega
  have hfz_eq : freeShift g z = freeShift w z_R := by
    dsimp only [z_R, basePt, w, z₀]; rw [← freeShift_add]; congr 1; ext k; simp
  have hs_w := hshift z_R w hw_reg
  have hbase_w : basePt (freeShift w z_R) = z_R := by
    dsimp only [basePt]; rw [← freeShift_add, hs_w.1, sub_add_cancel,
      show (reg z_R).lower = 0 from funext (hbasePt_zero z), freeShift_zero]
  have hlow_w : -(reg (freeShift w z_R)).lower = w := by
    rw [hs_w.1]; ext k; simp [z_R, hbasePt_zero z k]
  exact ⟨g, hg_mem, ⟨b₁ + b₂, rfl⟩, hfz_eq ▸ ⟨i, P, hbase_w.symm ▸ hP, hlow_w.symm ▸ hw_choose⟩⟩

end RegionAlignedMultiplesMarker

section StrongZnGenShiftTheorem

private lemma exists_signed_shift_mem_of_region_cov {n D : ℕ}
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hzero : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x k, (reg x).sideCard k = D ∨ (reg x).sideCard k = D + 1)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    {M : Set (addFreePart Bool (Fin n → ℤ))} {i : Fin n} {α : ℤ}
    (hα : α ≠ 0) (hα_le : α.natAbs ≤ D)
    (hcov : ∀ z : addFreePart Bool (Fin n → ℤ),
      ∃ g ∈ (reg z).toSet, (∃ c : ℤ, g = c • (α • stdBasisVec n i)) ∧ freeShift g z ∈ M)
    (x : addFreePart Bool (Fin n → ℤ)) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ k ≤ 2 * D + 1,
      freeShift ((s * (k : ℤ) * (α.natAbs : ℤ)) • stdBasisVec n i) x ∈ M := by
  let B : ℤ := s * ((D + 1 : ℕ) : ℤ)
  let y := freeShift (B • stdBasisVec n i) x
  let U := reg y
  have hU0 : (0 : Fin n → ℤ) ∈ U.toSet := hzero y
  have hU0i := hU0 i; simp only [Pi.zero_apply] at hU0i
  have hUside : U.sideCard i = D ∨ U.sideCard i = D + 1 := hside y i
  rw [GenIntRect.sideCard_def] at hUside
  let A : ℤ := (α.natAbs : ℤ)
  have hA_pos : 0 < A := by dsimp only [A]; have := Int.natAbs_pos.mpr hα; omega
  let L : ℤ := B + U.lower i
  let r : ℤ := (-L) % A
  have hr_nn : 0 ≤ r := Int.emod_nonneg (-L) (ne_of_gt hA_pos)
  have hr_lt : r < A := Int.emod_lt_of_pos (-L) hA_pos
  have hdvd_Lr : A ∣ L + r := ⟨-((-L) / A), by dsimp only [r]; rw [Int.emod_def]; ring⟩
  let t₀ : ℤ := U.lower i + r
  have ht₀_mem : t₀ • stdBasisVec n i ∈ U.toSet := fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp only [Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one]
      dsimp only [t₀, A] at hr_nn hr_lt ⊢; omega
    · simpa [stdBasisVec_ne hki] using hU0 k
  let z := freeShift (t₀ • stdBasisVec n i) y
  obtain ⟨g, hg_mem, ⟨c, rfl⟩, hw_M⟩ := hcov z
  have hcomb_i : U.lower i ≤ t₀ + c * α ∧ t₀ + c * α ≤ U.upper i := by
    have href := hshift y _ ht₀_mem
    have hgi := hg_mem i
    have hlo : (reg z).lower i = U.lower i - t₀ := by
      have := congr_fun href.1 i
      simpa [z, U, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self] using this
    have hhi : (reg z).upper i = U.upper i - t₀ := by
      have := congr_fun href.2 i
      simpa [z, U, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self] using this
    simp only [Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one] at hgi
    omega
  let total : ℤ := L + r + c * α
  have htotal_eq : total = B + (t₀ + c * α) := by dsimp only [total, L, t₀]; ring
  have hstotal_bounds : 1 ≤ s * total ∧ s * total ≤ ((2 * D + 1 : ℕ) : ℤ) := by
    rw [htotal_eq]; rcases hs with rfl | rfl <;> (dsimp only [B]; push_cast; omega)
  have hdvd_α : A ∣ α := by
    rcases Int.natAbs_eq α with h | h
    · exact ⟨1, by dsimp only [A]; omega⟩
    · exact ⟨-1, by dsimp only [A]; omega⟩
  have hdvd_stotal : A ∣ s * total :=
    dvd_mul_of_dvd_right (dvd_add hdvd_Lr (dvd_mul_of_dvd_right hdvd_α c)) s
  obtain ⟨k, hk⟩ := hdvd_stotal
  have hk_pos : 1 ≤ k := by
    by_contra hle; have hk0 : k ≤ 0 := by omega
    have : A * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hA_pos) hk0
    omega
  have hk_le : k ≤ ((2 * D + 1 : ℕ) : ℤ) := by
    have : k ≤ A * k := le_mul_of_one_le_left (by omega) (by omega)
    omega
  refine ⟨k.toNat, by omega, ?_⟩
  have hvec_eq : (s * ((k.toNat : ℕ) : ℤ) * (α.natAbs : ℤ)) • stdBasisVec n i =
      (B + t₀ + c * α) • stdBasisVec n i := by
    congr 1
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
    have hk_cast : ((k.toNat : ℕ) : ℤ) = k := by omega
    calc s * ((k.toNat : ℕ) : ℤ) * (α.natAbs : ℤ)
        = s * (A * k) := by rw [hk_cast]; dsimp only [A]; ring
      _ = s * (s * total) := by rw [← hk]
      _ = (s * s) * total := by ring
      _ = total := by rw [hss, one_mul]
      _ = B + t₀ + c * α := by rw [htotal_eq]; ring
  have hshift_eq : freeShift ((s * ((k.toNat : ℕ) : ℤ) * (α.natAbs : ℤ)) • stdBasisVec n i) x =
      freeShift (c • (α • stdBasisVec n i)) z := by
    rw [hvec_eq]; dsimp only [z, y]; rw [← freeShift_add, ← freeShift_add]
    congr 1; ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rwa [hshift_eq]

/-- Clopen strong marker theorem on $F(2^{\mathbb{Z}^n})$ for nonzero multiples of the standard
generators: for $n, d_0 \ge 1$ and arbitrary nonzero integers $\alpha_{i,j}$, there exist
$D_1 \ge d_0$ and a clopen $d_0$-separated set $M \subseteq F(2^{\mathbb{Z}^n})$ hitting both
positive and negative $(\alpha_{i,j} \mathbf{e}_i)$-rays within $D_1$ steps from every point $x$. -/
theorem thm_strongZngen_shift {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    (m : Fin n → ℕ) (α : (i : Fin n) → Fin (m i) → ℤ)
    (hα : ∀ (i : Fin n) (j : Fin (m i)), α i j ≠ 0) :
    ∃ D₁ : ℕ, d₀ ≤ D₁ ∧ ∃ M : Set (addFreePart Bool (Fin n → ℤ)), IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℕ∞) ≤ orbitDist x y) ∧
      (∀ (i : Fin n) (j : Fin (m i)) (x : addFreePart Bool (Fin n → ℤ)),
        (∃ a ≤ D₁, freeShift ((a : ℤ) • (α i j • stdBasisVec n i)) x ∈ M) ∧
        (∃ b ≤ D₁, freeShift ((-(b : ℤ)) • (α i j • stdBasisVec n i)) x ∈ M)) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m_dim =>
    let D := strongShiftD1 (m_dim + 1) (Finset.univ.sup (multiplesReq d₀ m α)) (Nat.succ_pos m_dim)
    have hD_ge : d₀ + 1 ≤ D := d0_add_one_le_strongShiftD1_multiples hd₀ m α
    obtain ⟨reg, hreg_lc, hside, hzero, hshift, _, _, _⟩ :=
      exists_clopen_rect_region_map_bool_intVec (m_dim + 1) D (by omega)
    obtain ⟨M, hM_clop, hM_sep, hM_cov⟩ :=
      exists_clopen_strong_marker_multiples_of_region hd₀ m α hα reg hreg_lc hzero hside hshift
    refine ⟨2 * D + 1, by omega, M, hM_clop, hM_sep, fun i j x ↦ ?_⟩
    have hα_le : (α i j).natAbs ≤ D := natAbs_le_strongShiftD1_multiples hd₀ m α hα i j
    let s₀ : ℤ := if 0 < α i j then 1 else -1
    have hs₀ : s₀ = 1 ∨ s₀ = -1 := by dsimp only [s₀]; split_ifs <;> [left; right] <;> rfl
    have hs₀_neg : -s₀ = 1 ∨ -s₀ = -1 := by rcases hs₀ with h | h <;> rw [h] <;> decide
    have hs₀_mul : s₀ * ((α i j).natAbs : ℤ) = α i j := by dsimp only [s₀]; split_ifs <;> omega
    constructor
    · obtain ⟨a, ha_le, ha_mem⟩ := exists_signed_shift_mem_of_region_cov hzero hside hshift
        (hα i j) hα_le (hM_cov i j) x s₀ hs₀
      refine ⟨a, ha_le, ?_⟩
      rwa [show (a : ℤ) • (α i j • stdBasisVec (m_dim + 1) i) =
          (s₀ * (a : ℤ) * ((α i j).natAbs : ℤ)) • stdBasisVec (m_dim + 1) i by
        rw [smul_smul]; congr 1
        calc (a : ℤ) * α i j = (a : ℤ) * (s₀ * ((α i j).natAbs : ℤ)) := by rw [hs₀_mul]
          _ = s₀ * (a : ℤ) * ((α i j).natAbs : ℤ) := by ring]
    · obtain ⟨b, hb_le, hb_mem⟩ := exists_signed_shift_mem_of_region_cov hzero hside hshift
        (hα i j) hα_le (hM_cov i j) x (-s₀) hs₀_neg
      refine ⟨b, hb_le, ?_⟩
      rwa [show (-(b : ℤ)) • (α i j • stdBasisVec (m_dim + 1) i) =
          (-s₀ * (b : ℤ) * ((α i j).natAbs : ℤ)) • stdBasisVec (m_dim + 1) i by
        rw [smul_smul]; congr 1
        calc -(b : ℤ) * α i j = -(b : ℤ) * (s₀ * ((α i j).natAbs : ℤ)) := by rw [hs₀_mul]
          _ = -s₀ * (b : ℤ) * ((α i j).natAbs : ℤ) := by ring]

end StrongZnGenShiftTheorem

section MainGenTheorem

/-- General-generator clopen strong marker theorem on $F(2^{\mathbb{Z}^n})$: for $n, d_0 \ge 1$ and
any finite set $S \subseteq \mathbb{Z}^n$ whose elements each have support size $1$ or $n$, there
exist $\Delta \ge d_0$ and a clopen $d_0$-orbit-separated set $M \subseteq F(2^{\mathbb{Z}^n})$
hitting every generator $g \in S$ both positively and negatively within $\Delta$ steps. -/
theorem thm_maingen {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    (S : Finset (Fin n → ℤ))
    (hS : ∀ g ∈ S,
      (Finset.univ.filter fun i : Fin n ↦ g i ≠ 0).card = 1 ∨
      (Finset.univ.filter fun i : Fin n ↦ g i ≠ 0).card = n) :
    ∃ Δ : ℕ, d₀ ≤ Δ ∧ ∃ M : Set (addFreePart Bool (Fin n → ℤ)), IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℕ∞) ≤ orbitDist x y) ∧
      (∀ g ∈ S, ∀ x : addFreePart Bool (Fin n → ℤ),
        (∃ a ≤ Δ, freeShift ((a : ℤ) • g) x ∈ M) ∧
        (∃ b ≤ Δ, freeShift ((-(b : ℤ)) • g) x ∈ M)) := by
  classical
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m_dim =>
    let S_axial : Finset (Fin (m_dim + 1) → ℤ) :=
      S.filter fun g ↦ (Finset.univ.filter fun i : Fin (m_dim + 1) ↦ g i ≠ 0).card = 1
    let S_slanted : Finset (Fin (m_dim + 1) → ℤ) := S \ S_axial
    let m₀ : ℕ := S_slanted.card
    let e_sl : Fin m₀ ≃ S_slanted := S_slanted.equivFin.symm
    let vs : Fin m₀ → (Fin (m_dim + 1) → ℤ) := fun k ↦ (e_sl k).1
    have hvs : ∀ (k : Fin m₀) (j : Fin (m_dim + 1)), vs k j ≠ 0 := by
      intro k j
      have hmem := Finset.mem_sdiff.mp (e_sl k).2
      have hcard_n : (Finset.univ.filter fun i : Fin (m_dim + 1) ↦ vs k i ≠ 0).card = m_dim + 1 :=
        (hS (vs k) hmem.1).resolve_left fun h1 ↦
          hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, h1⟩)
      have heq_univ : (Finset.univ.filter fun i : Fin (m_dim + 1) ↦ vs k i ≠ 0) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [Finset.card_univ, Fintype.card_fin, hcard_n])
      have hj : j ∈ Finset.univ.filter fun i : Fin (m_dim + 1) ↦ vs k i ≠ 0 := by
        rw [heq_univ]; exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2
    let S_ax : Fin (m_dim + 1) → Finset (Fin (m_dim + 1) → ℤ) :=
      fun i ↦ S_axial.filter fun g ↦ g i ≠ 0
    let m : Fin (m_dim + 1) → ℕ := fun i ↦ (S_ax i).card
    let e_ax : (i : Fin (m_dim + 1)) → Fin (m i) ≃ S_ax i := fun i ↦ (S_ax i).equivFin.symm
    let α : (i : Fin (m_dim + 1)) → Fin (m i) → ℤ := fun i j ↦ (e_ax i j).1 i
    have hα : ∀ (i : Fin (m_dim + 1)) (j : Fin (m i)), α i j ≠ 0 := fun i j ↦
      (Finset.mem_filter.mp (e_ax i j).2).2
    let D₁ := strongShiftD1 (m_dim + 1) (Finset.univ.sup (multiplesReq d₀ m α)) (Nat.succ_pos m_dim)
    have hD₁ : d₀ + 1 ≤ D₁ := d0_add_one_le_strongShiftD1_multiples hd₀ m α
    have hD₁_pos : 1 ≤ D₁ := by omega
    have hα_le : ∀ (i : Fin (m_dim + 1)) (j : Fin (m i)), (α i j).natAbs ≤ D₁ :=
      natAbs_le_strongShiftD1_multiples hd₀ m α hα
    let B_sl : ℕ := Finset.univ.sup fun k : Fin m₀ ↦
      2 ^ (m_dim + 1 + 1) * (slantedMuSeq d₀ D₁ vs (k.val + 1) + 1) * intVecSupNorm (vs k)
    let q : ℕ := 2 * (B_sl + 1)
    have hq : 1 ≤ q := by dsimp only [q]; omega
    have hΔ_even : Even (q * D₁) := ⟨(B_sl + 1) * D₁, by dsimp only [q]; ring⟩
    have hΔ_big : ∀ k : Fin m₀,
        2 ^ (m_dim + 1 + 1) * (slantedMuSeq d₀ D₁ vs (k.val + 1) + 1) * intVecSupNorm (vs k) <
          q * D₁ := fun k ↦ by
      have hle_B : 2 ^ (m_dim + 1 + 1) * (slantedMuSeq d₀ D₁ vs (k.val + 1) + 1) *
          intVecSupNorm (vs k) ≤ B_sl :=
        Finset.le_sup (f := fun k' : Fin m₀ ↦
          2 ^ (m_dim + 1 + 1) * (slantedMuSeq d₀ D₁ vs (k'.val + 1) + 1) * intVecSupNorm (vs k'))
          (Finset.mem_univ k)
      have hq_le : q ≤ q * D₁ := Nat.le_mul_of_pos_right q hD₁_pos
      dsimp only [q] at hq_le ⊢; omega
    obtain ⟨reg, hreg_lc, hside, hzero, hshift, _, _, _⟩ :=
      exists_clopen_rect_region_map_bool_intVec (m_dim + 1) (q * D₁) (Nat.mul_pos hq hD₁_pos)
    obtain ⟨M_tilde, hMt_clop, hMt_sep, hMt_cov⟩ :=
      exists_clopen_strong_marker_multiples_of_region hd₀ m α hα (refineRegionMap D₁ q reg)
        (isLocallyConstant_refineRegionMap D₁ q hreg_lc)
        (zero_mem_refineRegionMap hD₁_pos hq hzero hside)
        (refineRegionMap_sideCard hD₁_pos hq hzero hside)
        (refineRegionMap_shift hD₁_pos hq hzero hside hshift)
    obtain ⟨M, hM_clop, hM_sep, hcov_sl, hcov_ax⟩ :=
      exists_clopen_strongMarker_of_refined_axial (Nat.succ_pos m_dim) hd₀ hD₁ hq hΔ_even
        vs hvs hΔ_big m α hα hα_le reg hreg_lc hzero hside hshift M_tilde
        hMt_clop hMt_sep hMt_cov
    have hD₁_le_qD₁ : D₁ ≤ q * D₁ := Nat.le_mul_of_pos_left D₁ hq
    refine ⟨4 * (q * D₁) + 2, by omega, M, hM_clop, hM_sep, fun g hg x ↦ ?_⟩
    by_cases hg_ax : g ∈ S_axial
    · have hcard1 : (Finset.univ.filter fun i : Fin (m_dim + 1) ↦ g i ≠ 0).card = 1 :=
        (Finset.mem_filter.mp hg_ax).2
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcard1
      have hgi : g i ≠ 0 := by
        have : i ∈ Finset.univ.filter fun k : Fin (m_dim + 1) ↦ g k ≠ 0 := by
          rw [hi_eq]; exact Finset.mem_singleton_self i
        exact (Finset.mem_filter.mp this).2
      have hg_ax_i : g ∈ S_ax i := Finset.mem_filter.mpr ⟨hg_ax, hgi⟩
      let j : Fin (m i) := (e_ax i).symm ⟨g, hg_ax_i⟩
      have hαij : α i j = g i := by
        change ((e_ax i) ((e_ax i).symm ⟨g, hg_ax_i⟩)).1 i = g i
        rw [Equiv.apply_symm_apply]
      have hg_eq : g = α i j • stdBasisVec (m_dim + 1) i := by
        ext k; by_cases hki : k = i
        · subst hki; simp [hαij, stdBasisVec_self]
        · have hk0 : g k = 0 := by
            by_contra hkne
            have hk_mem : k ∈ Finset.univ.filter fun r : Fin (m_dim + 1) ↦ g r ≠ 0 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkne⟩
            rw [hi_eq, Finset.mem_singleton] at hk_mem
            exact hki hk_mem
          simp [hk0, stdBasisVec_ne hki]
      rw [hg_eq]
      exact hcov_ax i j x
    · have hg_sl : g ∈ S_slanted := Finset.mem_sdiff.mpr ⟨hg, hg_ax⟩
      let k : Fin m₀ := e_sl.symm ⟨g, hg_sl⟩
      have hvs_k : vs k = g := by
        change (e_sl (e_sl.symm ⟨g, hg_sl⟩)).1 = g
        rw [Equiv.apply_symm_apply]
      rw [← hvs_k]
      exact hcov_sl k x

end MainGenTheorem

section EdgeColoringCorollaries

/-- Continuous proper $(2|S| + 1)$-edge-coloring of the Schreier graph on $F(2^{\mathbb{Z}^n})$
for any finite set $S \subseteq \mathbb{Z}^n$ whose elements each have support size $1$ or $n$. -/
theorem cor_coloring_gen {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → ℤ))
    (hS : ∀ g ∈ S,
      (Finset.univ.filter fun i : Fin n ↦ g i ≠ 0).card = 1 ∨
      (Finset.univ.filter fun i : Fin n ↦ g i ≠ 0).card = n) :
    ∃ c : (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).EdgeLabeling
        (Fin (2 * S.card + 1)),
      IsContinuousProperEdgeColoring (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) c := by
  obtain ⟨Δ, _, M, hM_clop, hM_sep, hM_cov⟩ := thm_maingen hn (one_le_coloringSepBound S) S hS
  exact exists_continuous_proper_edgeColoring_of_strongMarker S hM_clop hM_sep
    (fun g hg _ x ↦ hM_cov g hg x)

/-- Continuous proper $(2|S| + 1)$-edge-coloring of the Schreier graph on $F(2^{\mathbb{Z}^2})$
for an arbitrary finite set $S \subseteq \mathbb{Z}^2$. -/
theorem cor_coloring_dim2 (S : Finset (Fin 2 → ℤ)) :
    ∃ c : (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))).EdgeLabeling
        (Fin (2 * S.card + 1)),
      IsContinuousProperEdgeColoring (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))) c := by
  let S' : Finset (Fin 2 → ℤ) := S.erase 0
  have hS' : ∀ g ∈ S',
      (Finset.univ.filter fun i : Fin 2 ↦ g i ≠ 0).card = 1 ∨
      (Finset.univ.filter fun i : Fin 2 ↦ g i ≠ 0).card = 2 := by
    intro g hg
    have hg0 : g ≠ 0 := (Finset.mem_erase.mp hg).1
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hg0
    have hpos : 0 < (Finset.univ.filter fun j : Fin 2 ↦ g j ≠ 0).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hle : (Finset.univ.filter fun j : Fin 2 ↦ g j ≠ 0).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    omega
  have hG : schreierGraph (A := Bool) (S' : Set (Fin 2 → ℤ)) =
      schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ)) := by
    ext x y
    simp only [schreierGraph_adj_iff, Finset.mem_coe]
    refine and_congr_right fun hxy ↦ ⟨fun ⟨g, hg, hdir⟩ ↦ ⟨g, Finset.mem_of_mem_erase hg, hdir⟩,
      fun ⟨g, hg, hdir⟩ ↦ ⟨g, Finset.mem_erase.mpr ⟨fun h0 ↦ hxy <| by
        rcases hdir with h1 | h1 <;> simpa [h0] using h1, hg⟩, hdir⟩⟩
  obtain ⟨c', hc'⟩ := cor_coloring_gen (by decide : 1 ≤ 2) S' hS'
  have hcard : 2 * S'.card + 1 ≤ 2 * S.card + 1 := by
    have : S'.card ≤ S.card := Finset.card_erase_le
    omega
  let G' := schreierGraph (A := Bool) (S' : Set (Fin 2 → ℤ))
  have hcast : ∃ c : G'.EdgeLabeling (Fin (2 * S.card + 1)),
      IsContinuousProperEdgeColoring G' c := by
    let _ : TopologicalSpace G'.edgeSet := edgeQuotientTopology G'
    let _ : TopologicalSpace (Fin (2 * S'.card + 1)) := ⊥
    let _ : TopologicalSpace (Fin (2 * S.card + 1)) := ⊥
    exact ⟨c'.compRight (Fin.castLE hcard),
      hc'.1.compRight_of_injective (Fin.castLE_injective hcard),
      continuous_bot.comp hc'.2⟩
  dsimp only [G'] at hcast
  rwa [hG] at hcast

end EdgeColoringCorollaries

section NonVacuityWitnesses

private lemma intVecSupNorm_stdBasisVec_two (i : Fin 2) :
    intVecSupNorm (stdBasisVec 2 i) = 1 := by
  refine le_antisymm ((intVecSupNorm_le_iff _ 1).mpr fun j ↦ ?_)
    (by simpa [stdBasisVec_self] using natAbs_le_intVecSupNorm (stdBasisVec 2 i) i)
  by_cases hji : j = i
  · subst hji; simp [stdBasisVec_self]
  · simp [stdBasisVec_ne hji]

private lemma not_mem_of_two_separated {M : Set (addFreePart Bool (Fin 2 → ℤ))}
    (hM_sep : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (2 : ℕ∞) ≤ orbitDist x y)
    {y : addFreePart Bool (Fin 2 → ℤ)} (hy : y ∈ M) :
    freeShift (stdBasisVec 2 0) y ∉ M := fun hmem ↦ by
  have he₀_ne : stdBasisVec 2 0 ≠ 0 := stdBasisVec_ne_zero 0
  have hne : y ≠ freeShift (stdBasisVec 2 0) y :=
    fun heq ↦ he₀_ne (eq_zero_of_freeShift_eq heq.symm)
  have hdist := hM_sep y hy (freeShift (stdBasisVec 2 0) y) hmem hne ⟨stdBasisVec 2 0, rfl⟩
  rw [orbitDist_freeShift_eq, intVecSupNorm_stdBasisVec_two 0] at hdist
  exact absurd hdist (by decide)

/-- Concrete non-vacuity witness for `Arxiv250200598.thm_strongZngen_shift`: on
$F(2^{\mathbb{Z}^2})$ with $d_0 = 2$, $m = ![2, 1]$, $\alpha_0 = ![2, 3]$, and $\alpha_1 = ![5]$,
there exist $D_1 \ge 2$ and a clopen nonempty, co-nonempty, $2$-separated strong marker set $M$
hitting every $(\alpha_{i,j} \mathbf{e}_i)$-ray within $D_1$ steps. -/
theorem exists_witness_thm_strongZngen_shift :
    let m : Fin 2 → ℕ := ![2, 1]
    let α : (i : Fin 2) → Fin (m i) → ℤ :=
      fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => ![2, 3] | 1, _ => ![5]
    ∃ D₁ : ℕ, 2 ≤ D₁ ∧ ∃ M : Set (addFreePart Bool (Fin 2 → ℤ)),
      IsClopen M ∧ M.Nonempty ∧ Mᶜ.Nonempty ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (2 : ℕ∞) ≤ orbitDist x y) ∧
      (∀ (i : Fin 2) (j : Fin (m i)) (x : addFreePart Bool (Fin 2 → ℤ)),
        (∃ a ≤ D₁, freeShift ((a : ℤ) • (α i j • stdBasisVec 2 i)) x ∈ M) ∧
        (∃ b ≤ D₁, freeShift ((-(b : ℤ)) • (α i j • stdBasisVec 2 i)) x ∈ M)) := by
  let m : Fin 2 → ℕ := ![2, 1]
  let α : (i : Fin 2) → Fin (m i) → ℤ :=
    fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => ![2, 3] | 1, _ => ![5]
  have hα : ∀ (i : Fin 2) (j : Fin (m i)), α i j ≠ 0 := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, hi, j, hj with
    | 0, _, 0, _ => exact show (2 : ℤ) ≠ 0 by omega
    | 0, _, 1, _ => exact show (3 : ℤ) ≠ 0 by omega
    | 1, _, 0, _ => exact show (5 : ℤ) ≠ 0 by omega
  obtain ⟨D₁, hD₁, M, hM_clop, hM_sep, hM_cov⟩ :=
    thm_strongZngen_shift (n := 2) (d₀ := 2) (by decide) (by decide) m α hα
  have := nontrivial_addFreePart_bool_intVec 2
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin 2 → ℤ)))
  obtain ⟨a, _, haM⟩ := (hM_cov 0 ⟨0, by decide⟩ x₀).1
  exact ⟨D₁, hD₁, M, hM_clop, ⟨_, haM⟩, ⟨_, not_mem_of_two_separated hM_sep haM⟩, hM_sep, hM_cov⟩

/-- Concrete non-vacuity witness for `Arxiv250200598.thm_maingen`: on $F(2^{\mathbb{Z}^2})$ with
$d_0 = 2$ and $S = \{\mathbf{e}_0, \mathbf{e}_1, \mathbf{e}_0 + \mathbf{e}_1\}$, there exist
$\Delta \ge 2$ and a clopen nonempty, co-nonempty, $2$-separated strong marker set $M$ covering all
three generators positively and negatively within $\Delta$ steps. -/
theorem exists_witness_thm_maingen :
    let S : Finset (Fin 2 → ℤ) :=
      {stdBasisVec 2 0, stdBasisVec 2 1, stdBasisVec 2 0 + stdBasisVec 2 1}
    ∃ Δ : ℕ, 2 ≤ Δ ∧ ∃ M : Set (addFreePart Bool (Fin 2 → ℤ)),
      IsClopen M ∧ M.Nonempty ∧ Mᶜ.Nonempty ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (2 : ℕ∞) ≤ orbitDist x y) ∧
      (∀ g ∈ S, ∀ x : addFreePart Bool (Fin 2 → ℤ),
        (∃ a ≤ Δ, freeShift ((a : ℤ) • g) x ∈ M) ∧
        (∃ b ≤ Δ, freeShift ((-(b : ℤ)) • g) x ∈ M)) := by
  let S : Finset (Fin 2 → ℤ) :=
    {stdBasisVec 2 0, stdBasisVec 2 1, stdBasisVec 2 0 + stdBasisVec 2 1}
  have hS : ∀ g ∈ S,
      (Finset.univ.filter fun i : Fin 2 ↦ g i ≠ 0).card = 1 ∨
      (Finset.univ.filter fun i : Fin 2 ↦ g i ≠ 0).card = 2 := by
    intro g hg
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · left; decide
    · left; decide
    · right; decide
  obtain ⟨Δ, hΔ, M, hM_clop, hM_sep, hM_cov⟩ :=
    thm_maingen (n := 2) (d₀ := 2) (by decide) (by decide) S hS
  have := nontrivial_addFreePart_bool_intVec 2
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin 2 → ℤ)))
  have he₀S : stdBasisVec 2 0 ∈ S := by simp [S]
  obtain ⟨a, _, haM⟩ := (hM_cov _ he₀S x₀).1
  exact ⟨Δ, hΔ, M, hM_clop, ⟨_, haM⟩, ⟨_, not_mem_of_two_separated hM_sep haM⟩, hM_sep, hM_cov⟩

/-- Concrete non-vacuity witness for `Arxiv250200598.cor_coloring_dim2`: on $F(2^{\mathbb{Z}^2})$
with $S = \{\mathbf{e}_0, \mathbf{e}_1, \mathbf{e}_0 + \mathbf{e}_1\}$, there exists a continuous
proper $(2|S| + 1)$-edge-coloring `c` together with a point $x_0$ and two distinct incident edges
at $x_0$ receiving distinct colors. -/
theorem exists_witness_cor_coloring_dim2 :
    let S : Finset (Fin 2 → ℤ) :=
      {stdBasisVec 2 0, stdBasisVec 2 1, stdBasisVec 2 0 + stdBasisVec 2 1}
    let G := schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))
    ∃ (c : G.EdgeLabeling (Fin (2 * S.card + 1))) (x₀ : addFreePart Bool (Fin 2 → ℤ))
      (h₀ : G.Adj x₀ (freeShift (stdBasisVec 2 0) x₀))
      (h₁ : G.Adj x₀ (freeShift (stdBasisVec 2 1) x₀)),
      IsContinuousProperEdgeColoring G c ∧
      c ⟨s(x₀, freeShift (stdBasisVec 2 0) x₀), h₀⟩ ≠
        c ⟨s(x₀, freeShift (stdBasisVec 2 1) x₀), h₁⟩ := by
  let S : Finset (Fin 2 → ℤ) :=
    {stdBasisVec 2 0, stdBasisVec 2 1, stdBasisVec 2 0 + stdBasisVec 2 1}
  let G := schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))
  obtain ⟨c, hc⟩ := cor_coloring_dim2 S
  have := nontrivial_addFreePart_bool_intVec 2
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin 2 → ℤ)))
  have h₀ : G.Adj x₀ (freeShift (stdBasisVec 2 0) x₀) :=
    schreierGraph_adj_iff.mpr
      ⟨fun h ↦ stdBasisVec_ne_zero 0 (eq_zero_of_freeShift_eq h.symm),
        stdBasisVec 2 0, by simp [S], Or.inl rfl⟩
  have h₁ : G.Adj x₀ (freeShift (stdBasisVec 2 1) x₀) :=
    schreierGraph_adj_iff.mpr
      ⟨fun h ↦ stdBasisVec_ne_zero 1 (eq_zero_of_freeShift_eq h.symm),
        stdBasisVec 2 1, by simp [S], Or.inl rfl⟩
  have hne : c ⟨s(x₀, freeShift (stdBasisVec 2 0) x₀), h₀⟩ ≠
      c ⟨s(x₀, freeShift (stdBasisVec 2 1) x₀), h₁⟩ := fun hcol ↦ by
    have heq := (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc.1) x₀ _ _ h₀ h₁ hcol
    have hvec : stdBasisVec 2 0 = stdBasisVec 2 1 := freeShift_eq_iff_eq.mp heq
    have h0 := congr_fun hvec 0
    simp [stdBasisVec_self, stdBasisVec_ne (show (0 : Fin 2) ≠ 1 by decide)] at h0
  exact ⟨c, x₀, h₀, h₁, hc, hne⟩

end NonVacuityWitnesses

end Papers.arxiv_2502_00598
