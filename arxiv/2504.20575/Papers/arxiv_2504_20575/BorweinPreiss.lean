module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natthaya Boonyam, Parin Chaipunya, Poom Kumam, "Variational principles using a non-symmetric
non-triangular distance", arXiv:2504.20575 (v1), https://arxiv.org/abs/2504.20575v1. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_20575/README.md. -/

public import Papers.arxiv_2504_20575.Defs

/-!
# Borwein–Preiss Variational Principle for Non-Symmetric Non-Triangular Distances

Strong and weak forms of the Borwein–Preiss variational principle (`\label{thm: bpvp}` and
`\label{thm: bpvp weak form}`) for extended-real functionals $f \colon X \to \mathbb{R} \cup
\{+\infty\}$ with respect to right complete, right Hausdorff, separately right sequentially
$d$-lower semicontinuous distance functions (`arXiv:2504.20575v1`, Section 3).

## Main declarations

- `Papers.arxiv_2504_20575.bpPerturbation`: the infinite-series gauge perturbation
  $x \mapsto f(x) + \sum_{k=0}^\infty \delta_k d(x, z_k)$ in `WithTop ℝ`.
- `borwein_preiss`: strong Borwein–Preiss variational principle, establishing existence of
  $\bar{z} \in X$ and a sequence
  $(z_i)_{i=0}^\infty$ right $d$-convergent to $\bar{z}$ starting at the prescribed $z_0$ and
  satisfying the geometric radius bound $d(\bar{z}, z_i) \le \frac{\varepsilon}{2^i \delta_0}$ for
  all $i \in \mathbb{N}$, the descent estimate
  $f(\bar{z}) + \sum_{k=0}^\infty \delta_k d(\bar{z}, z_k) \le f(z_0)$, and the strict global
  minimization inequality for all $z \ne \bar{z}$.
- `borwein_preiss_weak`: weak Borwein–Preiss variational principle, deducing a unique global
  minimizer $\bar{z}$ of
  $f(\cdot) + \sum_{k=0}^\infty \delta_k d(\cdot, z_k)$ for any proper ($f \not\equiv +\infty$)
  right sequentially $d$-lower semicontinuous bounded-below function.
- `Papers.arxiv_2504_20575.not_borwein_preiss_weak_const_top`: counterexample on $\mathbb{R}$
  showing that when $f \equiv +\infty$ on $X$, the perturbed functional remains identically
  $+\infty$ and admits no unique minimizer.
- `Papers.arxiv_2504_20575.borwein_preiss_realQuarticBregman_witness`: intended-domain
  non-vacuity witness instantiating `borwein_preiss` and `borwein_preiss_weak` on $\mathbb{R}$
  equipped with the non-symmetric non-triangular quartic Bregman divergence $D_4$.

## Source correspondence

Read against `main.tex` (`arXiv:2504.20575v1`):

- Section 3, Theorem 3.1 (`\label{thm: bpvp}`, `main.tex` lines 431–524):
  `Papers.arxiv_2504_20575.borwein_preiss`.
- Section 3, Theorem 3.2 (`\label{thm: bpvp weak form}`, `main.tex` lines 527–534):
  `Papers.arxiv_2504_20575.borwein_preiss_weak`,
  `Papers.arxiv_2504_20575.not_borwein_preiss_weak_const_top`.

## Formalization Notes

- In Section 3, Theorem 3.2 (`\label{thm: bpvp weak form}`, `main.tex` lines 527–534), the weak
  form omits the properness condition $\exists x \in X,\, f(x) < +\infty$: if $X$ has at least two
  points and $f \equiv +\infty$, then $f(z) + \sum_{k=0}^\infty \delta_k d(z, z_k) = +\infty$ for
  every $z \in X$, so every point is a minimizer and no unique minimizer exists
  (`not_borwein_preiss_weak_const_top`). Adding properness $\exists x \in X,\, f(x) \ne \top$
  recovers the unique minimizer (`borwein_preiss_weak`).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_20575

section BorweinPreiss

variable {X : Type*}

/-- Perturbed Borwein–Preiss objective
$x \mapsto f(x) + \sum_{k=0}^\infty \delta_k d(x, z_k)$ taking values in
$\mathbb{R} \cup \{+\infty\}$ (`WithTop ℝ`). -/
noncomputable def bpPerturbation (d : X → X → ℝ) (f : X → WithTop ℝ)
    (δ : ℕ → ℝ) (z : ℕ → X) (x : X) : WithTop ℝ :=
  f x + ∑' k : ℕ, ((δ k * d x (z k) : ℝ) : WithTop ℝ)

/-- Definitional unfolding of `Papers.arxiv_2504_20575.bpPerturbation`. -/
theorem bpPerturbation_def (d : X → X → ℝ) (f : X → WithTop ℝ)
    (δ : ℕ → ℝ) (z : ℕ → X) (x : X) :
    bpPerturbation d f δ z x =
      f x + ∑' k : ℕ, ((δ k * d x (z k) : ℝ) : WithTop ℝ) := rfl

@[simp, grind =]
theorem bpPerturbation_apply (d : X → X → ℝ) (f : X → WithTop ℝ)
    (δ : ℕ → ℝ) (z : ℕ → X) (x : X) :
    bpPerturbation d f δ z x =
      f x + ∑' k : ℕ, ((δ k * d x (z k) : ℝ) : WithTop ℝ) := rfl

/-- Finite partial perturbation $x \mapsto f(x) + \sum_{k=0}^{n-1} \delta_k d(x, z_k)$ in
`WithTop ℝ`. -/
private def bpPartial (d : X → X → ℝ) (f : X → WithTop ℝ)
    (δ : ℕ → ℝ) (z : ℕ → X) (n : ℕ) (x : X) : WithTop ℝ :=
  f x + ∑ k ∈ Finset.range n, ((δ k * d x (z k) : ℝ) : WithTop ℝ)

private lemma bpPartial_zero (d : X → X → ℝ) (f : X → WithTop ℝ)
    (δ : ℕ → ℝ) (z : ℕ → X) (x : X) :
    bpPartial d f δ z 0 x = f x := by
  simp [bpPartial]

private lemma bpPartial_succ (d : X → X → ℝ) (f : X → WithTop ℝ)
    (δ : ℕ → ℝ) (z : ℕ → X) (n : ℕ) (x : X) :
    bpPartial d f δ z (n + 1) x =
      bpPartial d f δ z n x + ((δ n * d x (z n) : ℝ) : WithTop ℝ) := by
  simp [bpPartial, Finset.sum_range_succ, add_assoc]

private lemma continuous_const_coe_add (r : ℝ) :
    Continuous (fun s : WithTop ℝ ↦ (r : WithTop ℝ) + s) := by
  let e : WithTop ℝ ≃o WithTop ℝ :=
    { toFun := fun s ↦ (r : WithTop ℝ) + s
      invFun := fun s ↦ ((-r : ℝ) : WithTop ℝ) + s
      left_inv := fun s ↦ by
        cases s using WithTop.recTopCoe with
        | top => simp
        | coe x => dsimp only; rw [← WithTop.coe_add, ← WithTop.coe_add, neg_add_cancel_left]
      right_inv := fun s ↦ by
        cases s using WithTop.recTopCoe with
        | top => simp
        | coe x => dsimp only; rw [← WithTop.coe_add, ← WithTop.coe_add, add_neg_cancel_left]
      map_rel_iff' := fun {a b} ↦ by
        cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;>
          simp [← WithTop.coe_add] }
  exact e.toHomeomorph.continuous

/-- Step state used in the inductive Borwein–Preiss construction: at stage $i$, we carry the
finite list of centers $z_0, \dots, z_i$, the closed section $S_i \subseteq X$, membership
$z_i \in S_i$, finiteness $f(z_i) \ne \top$, the geometric radius bound
$d(z, z_i) \le \frac{\varepsilon}{2^i \delta_0}$, and the summability bound
$\delta_i d(z, z_i) \le \frac{1}{2^i}$ for all $z \in S_i$. -/
private structure BPStage (d : X → X → ℝ) (f : X → WithTop ℝ)
    (δ : ℕ → ℝ) (ε : ℝ) (i : ℕ) where
  centers : Fin (i + 1) → X
  sec : Set X
  mem_sec : centers (Fin.last i) ∈ sec
  fin_val : f (centers (Fin.last i)) ≠ ⊤
  closed_sec : IsRightSeqClosed d sec
  rad_le : ∀ z ∈ sec, d z (centers (Fin.last i)) ≤ ε / (2 ^ i * δ 0)

/-- **Borwein–Preiss variational principle** for non-symmetric non-triangular
distance functions: given a right complete, right Hausdorff, separately right sequentially
$d$-lower semicontinuous distance function $d$ on $X$, a right sequentially $d$-lower semicontinuous
function $f \colon X \to \mathbb{R} \cup \{+\infty\}$ bounded below, $\varepsilon > 0$, $z_0 \in X$
satisfying $f(z_0) < \inf_X f + \varepsilon$, and a sequence $(\delta_i)_{i=0}^\infty$ of positive
reals, there exist $\bar{z} \in X$ and a sequence $(z_i)_{i=0}^\infty$ in $X$ starting at $z_0$ and
right $d$-convergent to $\bar{z}$ such that:
1. $d(\bar{z}, z_i) \le \frac{\varepsilon}{2^i \delta_0}$ for all $i \in \mathbb{N}$;
2. $f(\bar{z}) + \sum_{k=0}^\infty \delta_k d(\bar{z}, z_k) \le f(z_0)$;
3. $f(\bar{z}) + \sum_{k=0}^\infty \delta_k d(\bar{z}, z_k) <
   f(z) + \sum_{k=0}^\infty \delta_k d(z, z_k)$ for all $z \in X \setminus \{\bar{z}\}$. -/
theorem borwein_preiss {d : X → X → ℝ} (hd : IsDistanceFunction d)
    (hcomp : IsRightComplete d) (hhaus : IsRightHausdorff d)
    (hdlsc : IsSeparatelyRightSeqLSC d)
    {f : X → WithTop ℝ} (hf : IsRightSeqLSC d f) (hbdd : BddBelow (range f))
    {ε : ℝ} (hε : 0 < ε) {z₀ : X} (hz₀ : f z₀ < (⨅ x, f x) + (ε : WithTop ℝ))
    {δ : ℕ → ℝ} (hδ : ∀ i, 0 < δ i) :
    ∃ z_bar : X, ∃ z_seq : ℕ → X,
      z_seq 0 = z₀ ∧
      RightConvergesTo d z_seq z_bar ∧
      (∀ i : ℕ, d z_bar (z_seq i) ≤ ε / (2 ^ i * δ 0)) ∧
      bpPerturbation d f δ z_seq z_bar ≤ f z₀ ∧
      ∀ z : X, z ≠ z_bar →
        bpPerturbation d f δ z_seq z_bar < bpPerturbation d f δ z_seq z := by
  classical
  have hf_z0_ne_top : f z₀ ≠ ⊤ := (lt_of_lt_of_le hz₀ le_top).ne
  obtain ⟨r₀, hr₀⟩ := WithTop.ne_top_iff_exists.mp hf_z0_ne_top
  have hinf_ne_top : (⨅ x, f x) ≠ ⊤ :=
    (lt_of_le_of_lt (ciInf_le hbdd z₀) (lt_top_iff_ne_top.mpr hf_z0_ne_top)).ne
  obtain ⟨m_inf, hm_inf⟩ := WithTop.ne_top_iff_exists.mp hinf_ne_top
  have hr₀_lt : r₀ < m_inf + ε := by
    have hlt := hz₀
    rw [← hr₀, ← hm_inf, ← WithTop.coe_add, WithTop.coe_lt_coe] at hlt
    exact hlt
  -- Base stage i = 0
  let S₀ : Set X := {z : X | f z + ((δ 0 * d z z₀ : ℝ) : WithTop ℝ) ≤ f z₀}
  have hz₀_mem_S₀ : z₀ ∈ S₀ := by simp [S₀, hd.self z₀]
  have hS₀_closed : IsRightSeqClosed d S₀ :=
    isRightSeqClosed_sublevelSetTop
      (hf.add ((hdlsc.2 z₀).const_mul_real (hδ 0).le)) (f z₀)
  have hS₀_rad : ∀ z ∈ S₀, d z z₀ ≤ ε / (2 ^ 0 * δ 0) := by
    intro z hz
    have hle_inf : (m_inf : WithTop ℝ) ≤ f z := hm_inf ▸ ciInf_le hbdd z
    have hf_z_ne_top : f z ≠ ⊤ := by
      have hle : f z ≤ f z + ((δ 0 * d z z₀ : ℝ) : WithTop ℝ) :=
        le_add_of_nonneg_right (WithTop.coe_le_coe.mpr (mul_nonneg (hδ 0).le (hd.nonneg z z₀)))
      exact (lt_of_le_of_lt (hle.trans hz) (lt_top_iff_ne_top.mpr hf_z0_ne_top)).ne
    obtain ⟨rz, hrz⟩ := WithTop.ne_top_iff_exists.mp hf_z_ne_top
    have hrz_ge : m_inf ≤ rz := WithTop.coe_le_coe.mp (hrz ▸ hle_inf)
    have hz' : rz + δ 0 * d z z₀ ≤ r₀ := by
      have h1 : f z + ((δ 0 * d z z₀ : ℝ) : WithTop ℝ) ≤ f z₀ := hz
      rw [← hrz, ← hr₀, ← WithTop.coe_add, WithTop.coe_le_coe] at h1
      exact h1
    rw [pow_zero, one_mul, le_div_iff₀ (hδ 0), mul_comm]
    linarith
  let η : ℕ → ℝ := fun k ↦ ε * δ k / (2 ^ k * δ 0)
  have hη_pos : ∀ k : ℕ, 0 < η k := fun k ↦
    div_pos (mul_pos hε (hδ k)) (mul_pos (by positivity) (hδ 0))
  let nextStage : ∀ (i : ℕ) (st : BPStage d f δ ε i),
      {st' : BPStage d f δ ε (i + 1) //
        (∀ k : Fin (i + 1), st'.centers k.castSucc = st.centers k) ∧
        st'.sec ⊆ st.sec ∧
        ∀ z : X,
          z ∈ st'.sec ↔
            z ∈ st.sec ∧
            f z + ∑ k : Fin (i + 2), ((δ k.1 * d z (st'.centers k) : ℝ) : WithTop ℝ) ≤
              f (st'.centers (Fin.last (i + 1))) +
                ∑ k : Fin (i + 1),
                  ((δ k.1 * d (st'.centers (Fin.last (i + 1))) (st.centers k) : ℝ) :
                    WithTop ℝ)} := fun i st ↦ by
    let g_i : X → WithTop ℝ := fun z ↦
      f z + ∑ k : Fin (i + 1), ((δ k.1 * d z (st.centers k) : ℝ) : WithTop ℝ)
    have hbdd_gi : BddBelow (g_i '' st.sec) := by
      obtain ⟨m, hm⟩ := bddBelow_range_withTop_iff.mp hbdd
      refine ⟨(m : WithTop ℝ), ?_⟩
      rintro _ ⟨x, _, rfl⟩
      have hsum : (0 : WithTop ℝ) ≤
          ∑ k : Fin (i + 1), ((δ k.1 * d x (st.centers k) : ℝ) : WithTop ℝ) := by
        rw [← WithTop.coe_sum]
        exact WithTop.coe_le_coe.mpr (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hδ k.1).le (hd.nonneg x (st.centers k)))
      simpa only [g_i, add_zero] using add_le_add (hm x) hsum
    have hfin_prev : g_i (st.centers (Fin.last i)) ≠ ⊤ := by
      dsimp only [g_i]
      rw [← WithTop.coe_sum]
      exact WithTop.add_ne_top.mpr ⟨st.fin_val, WithTop.coe_ne_top⟩
    have hex := exists_mem_le_csInf_add_pos hbdd_gi st.mem_sec hfin_prev (hη_pos (i + 1))
    let z_next : X := hex.choose
    have hz_next_mem : z_next ∈ st.sec := hex.choose_spec.1
    have hz_next_le : g_i z_next ≤ sInf (g_i '' st.sec) + (η (i + 1) : WithTop ℝ) :=
      hex.choose_spec.2.1
    have hz_next_fin_gi : g_i z_next ≠ ⊤ := hex.choose_spec.2.2
    have hz_next_fin : f z_next ≠ ⊤ := fun htop ↦
      hz_next_fin_gi (by dsimp only [g_i]; rw [htop, top_add])
    let c_next : Fin (i + 2) → X := Fin.snoc st.centers z_next
    have hc_last : c_next (Fin.last (i + 1)) = z_next := by simp [c_next]
    have hc_cast : ∀ k : Fin (i + 1), c_next k.castSucc = st.centers k :=
      fun k ↦ by simp [c_next]
    let g_next : X → WithTop ℝ := fun z ↦
      f z + ∑ k : Fin (i + 2), ((δ k.1 * d z (c_next k) : ℝ) : WithTop ℝ)
    have hg_next_eq : ∀ z : X,
        g_next z = g_i z + ((δ (i + 1) * d z z_next : ℝ) : WithTop ℝ) := by
      intro z
      dsimp only [g_next, g_i]
      rw [Fin.sum_univ_castSucc, hc_last, Fin.val_last]
      simp only [hc_cast, Fin.val_castSucc, add_assoc]
    let S_next : Set X := st.sec ∩ {z : X | g_next z ≤ g_i z_next}
    have hz_next_S_next : c_next (Fin.last (i + 1)) ∈ S_next := by
      rw [hc_last]
      refine ⟨hz_next_mem, ?_⟩
      change g_next z_next ≤ g_i z_next
      rw [hg_next_eq, hd.self z_next, mul_zero, WithTop.coe_zero, add_zero]
    have hS_next_closed : IsRightSeqClosed d S_next := by
      have hlsc_next : IsRightSeqLSC d g_next :=
        hf.add (isRightSeqLSC_finset_sum d Finset.univ fun k _ ↦
          (hdlsc.2 (c_next k)).const_mul_real (hδ k.1).le)
      exact st.closed_sec.inter (isRightSeqClosed_sublevelSetTop hlsc_next (g_i z_next))
    have hS_next_eta : ∀ z ∈ S_next, δ (i + 1) * d z z_next ≤ η (i + 1) := by
      intro z ⟨hz_prev, hz_sub⟩
      change g_next z ≤ g_i z_next at hz_sub
      rw [hg_next_eq] at hz_sub
      have hgi_z_fin : g_i z ≠ ⊤ := by
        have hle : g_i z ≤ g_i z + ((δ (i + 1) * d z z_next : ℝ) : WithTop ℝ) :=
          le_add_of_nonneg_right (WithTop.coe_le_coe.mpr
            (mul_nonneg (hδ (i + 1)).le (hd.nonneg z z_next)))
        exact (lt_of_le_of_lt (hle.trans hz_sub) (lt_top_iff_ne_top.mpr hz_next_fin_gi)).ne
      have hinf_le_gz : sInf (g_i '' st.sec) ≤ g_i z :=
        csInf_le hbdd_gi (mem_image_of_mem g_i hz_prev)
      have hinf_fin : sInf (g_i '' st.sec) ≠ ⊤ :=
        (lt_of_le_of_lt hinf_le_gz (lt_top_iff_ne_top.mpr hgi_z_fin)).ne
      obtain ⟨r_gz, hr_gz⟩ := WithTop.ne_top_iff_exists.mp hgi_z_fin
      obtain ⟨r_gn, hr_gn⟩ := WithTop.ne_top_iff_exists.mp hz_next_fin_gi
      obtain ⟨r_inf, hr_inf⟩ := WithTop.ne_top_iff_exists.mp hinf_fin
      have h1 : r_gz + δ (i + 1) * d z z_next ≤ r_gn := by
        rw [← hr_gz, ← hr_gn, ← WithTop.coe_add, WithTop.coe_le_coe] at hz_sub
        exact hz_sub
      have h2 : r_inf ≤ r_gz := by
        rw [← hr_inf, ← hr_gz, WithTop.coe_le_coe] at hinf_le_gz
        exact hinf_le_gz
      have h3 : r_gn ≤ r_inf + η (i + 1) := by
        rw [← hr_gn, ← hr_inf, ← WithTop.coe_add, WithTop.coe_le_coe] at hz_next_le
        exact hz_next_le
      linarith
    have hS_next_rad : ∀ z ∈ S_next,
        d z (c_next (Fin.last (i + 1))) ≤ ε / (2 ^ (i + 1) * δ 0) := by
      intro z hz
      rw [hc_last]
      have hmul : δ (i + 1) * d z z_next ≤ ε * δ (i + 1) / (2 ^ (i + 1) * δ 0) :=
        hS_next_eta z hz
      have hrew : ε * δ (i + 1) / (2 ^ (i + 1) * δ 0) =
          δ (i + 1) * (ε / (2 ^ (i + 1) * δ 0)) := by ring
      rw [hrew] at hmul
      exact le_of_mul_le_mul_left hmul (hδ (i + 1))
    refine ⟨⟨c_next, S_next, hz_next_S_next, hc_last ▸ hz_next_fin, hS_next_closed, hS_next_rad⟩,
      hc_cast, inter_subset_left, fun z ↦ ?_⟩
    change z ∈ st.sec ∧ g_next z ≤ g_i z_next ↔
      z ∈ st.sec ∧ g_next z ≤ g_i (c_next (Fin.last (i + 1)))
    rw [hc_last]
  -- Assemble full sequence of stages
  let stage0 : BPStage d f δ ε 0 :=
    { centers := fun _ ↦ z₀
      sec := S₀
      mem_sec := hz₀_mem_S₀
      fin_val := hf_z0_ne_top
      closed_sec := hS₀_closed
      rad_le := hS₀_rad }
  let stages : ∀ i : ℕ, BPStage d f δ ε i :=
    Nat.rec stage0 (fun i st ↦ (nextStage i st).1)
  have hstages_succ : ∀ i : ℕ, stages (i + 1) = (nextStage i (stages i)).1 := fun _ ↦ rfl
  let z_seq : ℕ → X := fun i ↦ (stages i).centers (Fin.last i)
  let S_seq : ℕ → Set X := fun i ↦ (stages i).sec
  have hz_seq_zero : z_seq 0 = z₀ := rfl
  have hcenters_eq : ∀ (j : ℕ) (k : Fin (j + 1)), (stages j).centers k = z_seq k.1 := by
    intro j
    induction j with
    | zero =>
      intro k
      have hk0 : k = 0 := Fin.ext (by omega)
      subst hk0; rfl
    | succ j ih =>
      intro k
      cases k using Fin.lastCases with
      | last => rfl
      | cast m =>
        rw [hstages_succ j, (nextStage j (stages j)).2.1 m, ih m, Fin.val_castSucc]
  have hbpPartial_eq : ∀ (j : ℕ) (x : X),
      f x + ∑ k : Fin (j + 1), ((δ k.1 * d x ((stages j).centers k) : ℝ) : WithTop ℝ) =
        bpPartial d f δ z_seq (j + 1) x := by
    intro j x
    dsimp only [bpPartial]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ((δ k * d x (z_seq k) : ℝ) : WithTop ℝ)) (j + 1)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hcenters_eq j k]
  have hS_step_sub : ∀ i : ℕ, S_seq (i + 1) ⊆ S_seq i :=
    fun i ↦ (nextStage i (stages i)).2.2.1
  have hS_anti : Antitone S_seq := antitone_nat_of_succ_le hS_step_sub
  have hS_closed : ∀ i : ℕ, IsRightSeqClosed d (S_seq i) := fun i ↦ (stages i).closed_sec
  have hz_mem : ∀ i : ℕ, z_seq i ∈ S_seq i := fun i ↦ (stages i).mem_sec
  have hS_rad_le : ∀ (i : ℕ), ∀ z ∈ S_seq i, d z (z_seq i) ≤ ε / (2 ^ i * δ 0) :=
    fun i z hz ↦ (stages i).rad_le z hz
  have hS_zero_iff : ∀ z : X,
      z ∈ S_seq 0 ↔ bpPartial d f δ z_seq 1 z ≤ bpPartial d f δ z_seq 0 z₀ := by
    intro z
    change (f z + ((δ 0 * d z z₀ : ℝ) : WithTop ℝ) ≤ f z₀) ↔ _
    simp [bpPartial, hz_seq_zero]
  have hS_succ_iff : ∀ (i : ℕ) (z : X),
      z ∈ S_seq (i + 1) ↔
        z ∈ S_seq i ∧
        bpPartial d f δ z_seq (i + 2) z ≤ bpPartial d f δ z_seq (i + 1) (z_seq (i + 1)) := by
    intro i z
    have hiff := (nextStage i (stages i)).2.2.2 z
    have hlhs := hbpPartial_eq (i + 1) z
    rw [hstages_succ i] at hlhs
    have hrhs := hbpPartial_eq i (z_seq (i + 1))
    change z ∈ S_seq (i + 1) ↔
      z ∈ S_seq i ∧
      f z + ∑ k : Fin (i + 2),
          ((δ k.1 * d z (((nextStage i (stages i)).1).centers k) : ℝ) : WithTop ℝ) ≤
        f (z_seq (i + 1)) + ∑ k : Fin (i + 1),
          ((δ k.1 * d (z_seq (i + 1)) ((stages i).centers k) : ℝ) : WithTop ℝ) at hiff
    rwa [hlhs, hrhs] at hiff
  -- Apply Cantor's intersection theorem
  let r_seq : ℕ → ℝ := fun i ↦ 2 * ε / (2 ^ i * δ 0)
  have hS_ball : ∀ i : ℕ, S_seq i ⊆ rightBall d (z_seq i) (r_seq i) := by
    intro i z hz
    rw [mem_rightBall_iff]
    have hle := hS_rad_le i z hz
    have hpos : 0 < ε / (2 ^ i * δ 0) := div_pos hε (mul_pos (by positivity) (hδ 0))
    have hlt : ε / (2 ^ i * δ 0) < r_seq i := by
      dsimp only [r_seq]
      have : 2 * ε / (2 ^ i * δ 0) = 2 * (ε / (2 ^ i * δ 0)) := by ring
      linarith
    exact hle.trans_lt hlt
  have hr_lim : Tendsto r_seq atTop (𝓝 0) := by
    have hrew : r_seq = fun i : ℕ ↦ (2 * ε / δ 0) * (1 / 2 : ℝ) ^ i := by
      ext i; dsimp only [r_seq]; rw [one_div, inv_pow]; ring
    rw [hrew, ← mul_zero (2 * ε / δ 0)]
    exact tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨z_bar, hz_conv, hInter⟩ :=
    cantor_intersection hd hcomp hhaus hS_anti hS_closed hz_mem hS_ball hr_lim
  have hz_bar_mem : ∀ i : ℕ, z_bar ∈ S_seq i := fun i ↦ by
    have : z_bar ∈ ⋂ k : ℕ, S_seq k := hInter.symm ▸ mem_singleton z_bar
    exact mem_iInter.mp this i
  have hbound_a : ∀ i : ℕ, d z_bar (z_seq i) ≤ ε / (2 ^ i * δ 0) :=
    fun i ↦ hS_rad_le i z_bar (hz_bar_mem i)
  have hnonneg_bar : ∀ k : ℕ, 0 ≤ δ k * d z_bar (z_seq k) :=
    fun k ↦ mul_nonneg (hδ k).le (hd.nonneg z_bar (z_seq k))
  have hS_le_stage : ∀ (j : ℕ), ∀ w ∈ S_seq j,
      bpPartial d f δ z_seq (j + 1) w ≤ bpPartial d f δ z_seq j (z_seq j) := by
    intro j w hw
    cases j with
    | zero => simpa [hz_seq_zero] using (hS_zero_iff w).mp hw
    | succ m => exact ((hS_succ_iff m w).mp hw).2
  have hseq_anti : Antitone (fun j : ℕ ↦ bpPartial d f δ z_seq j (z_seq j)) :=
    antitone_nat_of_succ_le fun j ↦ hS_le_stage j (z_seq (j + 1)) (hS_step_sub j (hz_mem (j + 1)))
  have hbar_partial_le_stage : ∀ {j q : ℕ}, j ≤ q →
      bpPartial d f δ z_seq (q + 1) z_bar ≤ bpPartial d f δ z_seq j (z_seq j) :=
    fun hjq ↦ (hS_le_stage _ z_bar (hz_bar_mem _)).trans (hseq_anti hjq)
  have hf_bar_fin : f z_bar ≠ ⊤ := by
    have hle0 : f z_bar ≤ bpPartial d f δ z_seq 1 z_bar := by
      dsimp only [bpPartial]
      rw [Finset.sum_range_one]
      exact le_add_of_nonneg_right (WithTop.coe_le_coe.mpr (hnonneg_bar 0))
    have h0 : bpPartial d f δ z_seq 0 (z_seq 0) = f z₀ := by simp [bpPartial_zero, hz_seq_zero]
    exact (lt_of_le_of_lt (hle0.trans ((hbar_partial_le_stage (Nat.zero_le 0)).trans_eq h0))
      (lt_top_iff_ne_top.mpr hf_z0_ne_top)).ne
  obtain ⟨rb, hrb⟩ := WithTop.ne_top_iff_exists.mp hf_bar_fin
  have htend_bar : Tendsto (fun N : ℕ ↦ bpPartial d f δ z_seq N z_bar) atTop
      (𝓝 (bpPerturbation d f δ z_seq z_bar)) := by
    have hlim := ((continuous_const_coe_add rb).tendsto _).comp
      (tendsto_sum_range_coe_withTop_of_nonneg hnonneg_bar)
    dsimp only [Function.comp_def] at hlim
    simpa only [bpPartial, bpPerturbation, ← hrb] using hlim
  have hbar_pert_le_stage : ∀ j : ℕ,
      bpPerturbation d f δ z_seq z_bar ≤ bpPartial d f δ z_seq j (z_seq j) := by
    intro j
    refine le_of_tendsto htend_bar (eventually_atTop.mpr ⟨j + 1, fun N hN ↦ ?_⟩)
    obtain ⟨dN, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hle_idx : j ≤ j + dN := Nat.le_add_right j dN
    have hrew : j + 1 + dN = (j + dN) + 1 := by omega
    rw [hrew]
    exact hbar_partial_le_stage hle_idx
  have hbound_b : bpPerturbation d f δ z_seq z_bar ≤ f z₀ := by
    simpa [bpPartial_zero, hz_seq_zero] using hbar_pert_le_stage 0
  have hbound_c : ∀ z : X, z ≠ z_bar →
      bpPerturbation d f δ z_seq z_bar < bpPerturbation d f δ z_seq z := by
    intro z hzne
    have hz_not_inter : z ∉ ⋂ i : ℕ, S_seq i := by
      rw [hInter, mem_singleton_iff]; exact hzne
    rw [mem_iInter, not_forall] at hz_not_inter
    obtain ⟨i₀, hi₀⟩ := hz_not_inter
    have hex_gt : ∃ j : ℕ,
        bpPartial d f δ z_seq j (z_seq j) < bpPartial d f δ z_seq (j + 1) z := by
      let j := Nat.find (⟨i₀, hi₀⟩ : ∃ k : ℕ, z ∉ S_seq k)
      have hj_not : z ∉ S_seq j := Nat.find_spec (⟨i₀, hi₀⟩ : ∃ k : ℕ, z ∉ S_seq k)
      cases hjeq : j with
      | zero =>
        rw [hjeq, hS_zero_iff, not_le] at hj_not
        exact ⟨0, by simpa [hz_seq_zero] using hj_not⟩
      | succ m =>
        have hm_lt : m < j := by omega
        have hm_mem : z ∈ S_seq m := by
          by_contra hnot
          exact (Nat.find_min (⟨i₀, hi₀⟩ : ∃ k : ℕ, z ∉ S_seq k) hm_lt) hnot
        rw [hjeq, hS_succ_iff, not_and, not_le] at hj_not
        exact ⟨m + 1, hj_not hm_mem⟩
    obtain ⟨j, hj_gt⟩ := hex_gt
    have hnonneg_z : ∀ k : ℕ, 0 ≤ δ k * d z (z_seq k) :=
      fun k ↦ mul_nonneg (hδ k).le (hd.nonneg z (z_seq k))
    have hpart_le_pert : bpPartial d f δ z_seq (j + 1) z ≤ bpPerturbation d f δ z_seq z :=
      add_le_add le_rfl (sum_range_le_tsum_coe_withTop_of_nonneg hnonneg_z (j + 1))
    exact ((hbar_pert_le_stage j).trans_lt hj_gt).trans_le hpart_le_pert
  exact ⟨z_bar, z_seq, hz_seq_zero, hz_conv, hbound_a, hbound_b, hbound_c⟩

/-- **Borwein–Preiss variational principle: Weak form**: for any
proper ($\exists x \in X,\, f(x) \ne \top$) right sequentially $d$-lower semicontinuous function
$f \colon X \to \mathbb{R} \cup \{+\infty\}$ bounded below and any sequence
$(\delta_i)_{i=0}^\infty$ of positive reals, there exist $\bar{z} \in X$ and a sequence
$(z_i)_{i=0}^\infty$ right $d$-convergent to $\bar{z}$ such that $\bar{z}$ is the unique global
minimizer of $x \mapsto f(x) + \sum_{k=0}^\infty \delta_k d(x, z_k)$ (with finite minimum
value). -/
theorem borwein_preiss_weak {d : X → X → ℝ} (hd : IsDistanceFunction d)
    (hcomp : IsRightComplete d) (hhaus : IsRightHausdorff d)
    (hdlsc : IsSeparatelyRightSeqLSC d)
    {f : X → WithTop ℝ} (hf : IsRightSeqLSC d f) (hbdd : BddBelow (range f))
    (hproper : ∃ x : X, f x ≠ ⊤)
    {δ : ℕ → ℝ} (hδ : ∀ i, 0 < δ i) :
    ∃ z_bar : X, ∃ z_seq : ℕ → X,
      RightConvergesTo d z_seq z_bar ∧
      bpPerturbation d f δ z_seq z_bar ≠ ⊤ ∧
      ∀ z : X, z ≠ z_bar →
        bpPerturbation d f δ z_seq z_bar < bpPerturbation d f δ z_seq z := by
  obtain ⟨x₀, hx₀⟩ := hproper
  have hbdd_univ : BddBelow (f '' univ) := by simpa [image_univ] using hbdd
  obtain ⟨z₀, -, hz₀_le, hz₀_fin⟩ :=
    exists_mem_le_csInf_add_pos hbdd_univ (mem_univ x₀) hx₀ (by norm_num : (0 : ℝ) < 1 / 2)
  rw [image_univ, ← iInf] at hz₀_le
  have hinf_fin : (⨅ x, f x) ≠ ⊤ :=
    (lt_of_le_of_lt (ciInf_le hbdd x₀) (lt_top_iff_ne_top.mpr hx₀)).ne
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hinf_fin
  have hz₀_lt : f z₀ < (⨅ x, f x) + ((1 : ℝ) : WithTop ℝ) := by
    refine hz₀_le.trans_lt ?_
    rw [← hm, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
    linarith
  obtain ⟨z_bar, z_seq, -, hz_conv, -, hle_z0, hstrict⟩ :=
    borwein_preiss hd hcomp hhaus hdlsc hf hbdd zero_lt_one hz₀_lt hδ
  have hfin : bpPerturbation d f δ z_seq z_bar ≠ ⊤ :=
    (lt_of_le_of_lt hle_z0 (lt_top_iff_ne_top.mpr hz₀_fin)).ne
  exact ⟨z_bar, z_seq, hz_conv, hfin, hstrict⟩

/-- **Counterexample to the unguarded weak Borwein–Preiss principle without properness**: on
$\mathbb{R}$ equipped with `realQuarticBregman` (which satisfies all distance hypotheses of Theorem
3.2), the constant function $f \equiv +\infty$ is right sequentially $d$-lower semicontinuous and
bounded below, yet for every sequence $(z_i)$ and positive weights $(\delta_i)$, the perturbed
function is identically $+\infty$ and therefore has no unique minimizer. -/
theorem not_borwein_preiss_weak_const_top :
    let d := realQuarticBregman
    let f : ℝ → WithTop ℝ := fun _ ↦ ⊤
    IsDistanceFunction d ∧ IsRightComplete d ∧ IsRightHausdorff d ∧
      IsSeparatelyRightSeqLSC d ∧ IsRightSeqLSC d f ∧ BddBelow (range f) ∧
      ∀ (δ : ℕ → ℝ), (∀ i, 0 < δ i) →
        ¬ ∃ z_bar : ℝ, ∃ z_seq : ℕ → ℝ,
          ∀ z : ℝ, z ≠ z_bar →
            bpPerturbation d f δ z_seq z_bar < bpPerturbation d f δ z_seq z := by
  refine ⟨isDistanceFunction_realQuarticBregman, isRightComplete_realQuarticBregman,
    isRightHausdorff_realQuarticBregman, isSeparatelyRightSeqLSC_realQuarticBregman,
    isRightSeqLSC_const _ ⊤, bddBelow_range_withTop_iff.mpr ⟨0, fun _ ↦ le_top⟩, ?_⟩
  intro δ _ ⟨z_bar, z_seq, hstrict⟩
  have hlt := hstrict (z_bar + 1) (by linarith)
  simp [bpPerturbation] at hlt

/-- Intended-domain non-vacuity witness for `borwein_preiss` on $(\mathbb{R}, D_4)$ with the
non-convex coercive potential $f(x) = x^2$. -/
theorem borwein_preiss_realQuarticBregman_witness :
    ∃ z_bar : ℝ, ∃ z_seq : ℕ → ℝ,
      z_seq 0 = 1 / 2 ∧
      RightConvergesTo realQuarticBregman z_seq z_bar ∧
      (∀ i : ℕ, realQuarticBregman z_bar (z_seq i) ≤ 1 / 2 ^ i) ∧
      bpPerturbation realQuarticBregman (fun x : ℝ ↦ ((x ^ 2 : ℝ) : WithTop ℝ))
        (fun i ↦ 1 / 2 ^ i) z_seq z_bar ≤ ((1 / 4 : ℝ) : WithTop ℝ) ∧
      ∀ z : ℝ, z ≠ z_bar →
        bpPerturbation realQuarticBregman (fun x : ℝ ↦ ((x ^ 2 : ℝ) : WithTop ℝ))
          (fun i ↦ 1 / 2 ^ i) z_seq z_bar <
        bpPerturbation realQuarticBregman (fun x : ℝ ↦ ((x ^ 2 : ℝ) : WithTop ℝ))
          (fun i ↦ 1 / 2 ^ i) z_seq z := by
  let f : ℝ → WithTop ℝ := fun x ↦ ((x ^ 2 : ℝ) : WithTop ℝ)
  have hf_lsc : IsRightSeqLSC realQuarticBregman f := by
    refine IsRightSeqContinuous.isRightSeqLSC fun x ↦ isRightSeqContinuousAt_coe_iff.mpr ?_
    intro u hu
    exact ((continuous_pow 2).tendsto x).comp (rightConvergesTo_realQuarticBregman_iff.mp hu)
  have hbdd : BddBelow (range f) :=
    bddBelow_range_withTop_iff.mpr ⟨0, fun x ↦ WithTop.coe_le_coe.mpr (sq_nonneg x)⟩
  have hinf_eq : (⨅ x : ℝ, f x) = (0 : WithTop ℝ) := by
    apply le_antisymm
    · simpa [f] using ciInf_le hbdd (0 : ℝ)
    · exact le_ciInf fun x ↦ WithTop.coe_le_coe.mpr (sq_nonneg x)
  have hz₀ : f (1 / 2 : ℝ) < (⨅ x : ℝ, f x) + ((1 : ℝ) : WithTop ℝ) := by
    rw [hinf_eq]
    change (((1 / 2 : ℝ) ^ 2 : ℝ) : WithTop ℝ) < ((0 + 1 : ℝ) : WithTop ℝ)
    rw [WithTop.coe_lt_coe]
    norm_num
  have hδ : ∀ i : ℕ, 0 < (1 / 2 ^ i : ℝ) := fun _ ↦ by positivity
  obtain ⟨z_bar, z_seq, hz0, hconv, hrad, hle, hstrict⟩ :=
    borwein_preiss isDistanceFunction_realQuarticBregman isRightComplete_realQuarticBregman
      isRightHausdorff_realQuarticBregman isSeparatelyRightSeqLSC_realQuarticBregman
      hf_lsc hbdd zero_lt_one hz₀ hδ
  refine ⟨z_bar, z_seq, hz0, hconv, fun i ↦ ?_, ?_, hstrict⟩
  · simpa using hrad i
  · have hf_half : f (1 / 2 : ℝ) = ((1 / 4 : ℝ) : WithTop ℝ) := by
      dsimp only [f]; norm_num
    rwa [hf_half] at hle

end BorweinPreiss

end Papers.arxiv_2504_20575
