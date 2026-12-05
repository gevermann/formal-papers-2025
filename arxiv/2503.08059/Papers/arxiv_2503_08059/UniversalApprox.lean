module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Li, Chengli Zhao, Xue Zhang, Xiaojun
   Duan, "Symbolic Neural Ordinary Differential Equations", arXiv:2503.08059 (v1),
   https://arxiv.org/abs/2503.08059. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08059.Defs
public import Papers.arxiv_2503_08059.MultiIndexCount
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Universal Approximation Theorem for Symbolic Neural Ordinary Differential Equations

Formalizes Theorem `\ref{universal}` (Universal Approximation Theorem for SNODEs) in Section 3.3
of `arXiv:2503.08059v1`:

1. **Subalgebra Closure of `SymNet` Realizations**: The family of scalar functions
   `(Fin m → ℝ) → ℝ` realized by `SymNet m 1` networks contains all constants and coordinate
   projections and is closed under addition, scalar multiplication, and pointwise multiplication
   (via depth padding, parallel chain zipping, and a single Hadamard product layer).
2. **Stone–Weierstrass Density on Compact Sets (`symNet_universal_approx_compact`)**: Because
   `SymNet` realizations form a point-separating subalgebra of $C(\mathbb{R}^m, \mathbb{R})$, any
   continuous map $\bm{F} : \mathbb{R}^m \to \mathbb{R}^{d_s}$ is uniformly approximated within
   any $\varepsilon > 0$ on any compact set $\mathcal{K} \subset \mathbb{R}^m$ by a $K$-layer
   `SymNet`.
3. **Trajectory-Space SNODE Approximation (`snode_universal_approximation`)**: Composing with
   the $q$-jet dictionary $\bm{L}_1$ of dimension $S_d(d_s, q)$ on any compact family of
   parameter-trajectory pairs $(\bm{u}, \bm{s})$ with continuous spatial derivatives up to
   order $q$ over a compact domain $\Omega \times [0, T]$ yields uniform $\varepsilon$-approximation
   of $\bm{F}(\bm{L}_1(\bm{u}, \bm{s}))$.

## Main declarations

* `IsScalarSymNet`: Predicate asserting that `g : (Fin m → ℝ) → ℝ` is realized by a `SymNet m 1`.
* `isScalarSymNet_const`, `isScalarSymNet_coord`, `IsScalarSymNet.add`, `IsScalarSymNet.smul`,
  `IsScalarSymNet.mul`: Subalgebra closure of `SymNet` realizations.
* `symNet_universal_approx_compact`: Uniform approximation of continuous maps
  `(Fin m → ℝ) → (Fin outDim → ℝ)` on any compact set `K : Set (Fin m → ℝ)` by a `SymNet`.
* `snode_universal_approximation`: Universal approximation theorem for SNODEs
  (Theorem `\ref{universal}`) over compact families of $q$-jet trajectories on $\Omega \times
  [0, T]$.

## Source correspondence

* Section 3.3, Theorem 1 (lines 314–324) in
  `Formatting-Instructions-LaTeX-2025.tex` (`arXiv:2503.08059v1`). See
  `README.md#formalization-notes` for compactness of `Ω` and the trajectory family, `C^q` spatial
  regularity, continuity of `F`, and the readout layer index `n = K + 1` (readout expression in
  Theorem 1, line 320 of `Formatting-Instructions-LaTeX-2025.tex`, matching Figure 1).
-/

public section

namespace Papers.arxiv_2503_08059

open NeuralNetwork

/-- Predicate asserting that a scalar function `g : (Fin m → ℝ) → ℝ` is realized exactly by
some `SymNet m 1`. -/
def IsScalarSymNet (m : ℕ) (g : (Fin m → ℝ) → ℝ) : Prop :=
  ∃ net : SymNet m 1, ∀ x, net.eval x 0 = g x

/-- Constant functions are realized by depth-`0` `SymNet`s. -/
theorem isScalarSymNet_const (m : ℕ) (c : ℝ) : IsScalarSymNet m (fun _ ↦ c) := by
  refine ⟨SymNet.ofAffine { weight := 0, bias := fun _ ↦ c }, fun x ↦ ?_⟩
  simp [SymNet.eval_ofAffine, AffineLayer.eval_apply]

/-- Coordinate projections `x ↦ x i` are realized by depth-`0` `SymNet`s. -/
theorem isScalarSymNet_coord (m : ℕ) (i : Fin m) : IsScalarSymNet m (fun x ↦ x i) := by
  classical
  refine ⟨SymNet.ofAffine {
    weight := Matrix.of fun _ j ↦ if j = i then (1 : ℝ) else 0
    bias := 0
  }, fun x ↦ ?_⟩
  simp [SymNet.eval_ofAffine, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]

/-- Padding a `SymNet` with `d` zero-weighted symbolic layers preserves its realized function. -/
private def padSymNet {m n : ℕ} (net : SymNet m n) : ℕ → SymNet m n
  | 0 => net
  | d + 1 => (padSymNet net d).extendZero 0

private lemma depth_padSymNet {m n : ℕ} (net : SymNet m n) (d : ℕ) :
    (padSymNet net d).depth = net.depth + d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [padSymNet, SymNet.depth_extendZero]
    omega

private lemma eval_padSymNet {m n : ℕ} (net : SymNet m n) (d : ℕ) (x : Fin m → ℝ) :
    (padSymNet net d).eval x = net.eval x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp [padSymNet, SymNet.eval_extendZero, ih]

/-- Shared-backbone zipper merging two equal-depth `SymNetChain`s into a single `SymNetChain`
together with affine readout projections recovering both intermediate feature vectors. -/
private structure ChainZip {k m mid₁ mid₂ : ℕ}
    (c₁ : SymNetChain k m mid₁) (c₂ : SymNetChain k m mid₂) where
  mid : ℕ
  chain : SymNetChain k m mid
  proj₁ : AffineLayer mid mid₁
  proj₂ : AffineLayer mid mid₂
  eval_proj₁ : ∀ x : Fin m → ℝ, proj₁.eval (chain.eval x) = c₁.eval x
  eval_proj₂ : ∀ x : Fin m → ℝ, proj₂.eval (chain.eval x) = c₂.eval x

private def chainZipNil (m : ℕ) :
    ChainZip (SymNetChain.nil (m := m)) SymNetChain.nil where
  mid := m
  chain := .nil
  proj₁ := { weight := 1, bias := 0 }
  proj₂ := { weight := 1, bias := 0 }
  eval_proj₁ x := by
    ext i
    simp [AffineLayer.eval_apply, Matrix.one_mulVec]
  eval_proj₂ x := by
    ext i
    simp [AffineLayer.eval_apply, Matrix.one_mulVec]

private def chainZipSnoc {k m mid₁ mid₂ w₁ w₂ : ℕ}
    {prev₁ : SymNetChain k m mid₁} {prev₂ : SymNetChain k m mid₂}
    (z : ChainZip prev₁ prev₂) (last₁ : SymNetLayer mid₁ w₁) (last₂ : SymNetLayer mid₂ w₂) :
    ChainZip (prev₁.snoc last₁) (prev₂.snoc last₂) :=
  let A₁ := last₁.affine.comp z.proj₁
  let A₂ := last₂.affine.comp z.proj₂
  let combinedAffine : AffineLayer z.mid ((w₁ + w₂) + (w₁ + w₂)) := {
    weight := Matrix.of fun idx j ↦
      Fin.addCases
        (Fin.addCases (fun i₁ ↦ A₁.weight (Fin.castAdd w₁ i₁) j)
          (fun i₂ ↦ A₂.weight (Fin.castAdd w₂ i₂) j))
        (Fin.addCases (fun i₁ ↦ A₁.weight (Fin.natAdd w₁ i₁) j)
          (fun i₂ ↦ A₂.weight (Fin.natAdd w₂ i₂) j)) idx
    bias := fun idx ↦
      Fin.addCases
        (Fin.addCases (fun i₁ ↦ A₁.bias (Fin.castAdd w₁ i₁))
          (fun i₂ ↦ A₂.bias (Fin.castAdd w₂ i₂)))
        (Fin.addCases (fun i₁ ↦ A₁.bias (Fin.natAdd w₁ i₁))
          (fun i₂ ↦ A₂.bias (Fin.natAdd w₂ i₂))) idx
  }
  let last : SymNetLayer z.mid (w₁ + w₂) := ⟨combinedAffine⟩
  {
    mid := (w₁ + w₂) + z.mid
    chain := z.chain.snoc last
    proj₁ := {
      weight := Matrix.of fun idx col ↦
        Fin.addCases
          (fun i₁ ↦ Fin.addCases
            (fun r ↦ if r = Fin.castAdd w₂ i₁ then (1 : ℝ) else 0)
            (fun _ ↦ 0) col)
          (fun j₁ ↦ Fin.addCases (fun _ ↦ 0) (fun c ↦ z.proj₁.weight j₁ c) col) idx
      bias := fun idx ↦ Fin.addCases (fun _ ↦ 0) (fun j₁ ↦ z.proj₁.bias j₁) idx
    }
    proj₂ := {
      weight := Matrix.of fun idx col ↦
        Fin.addCases
          (fun i₂ ↦ Fin.addCases
            (fun r ↦ if r = Fin.natAdd w₁ i₂ then (1 : ℝ) else 0)
            (fun _ ↦ 0) col)
          (fun j₂ ↦ Fin.addCases (fun _ ↦ 0) (fun c ↦ z.proj₂.weight j₂ c) col) idx
      bias := fun idx ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ z.proj₂.bias j₂) idx
    }
    eval_proj₁ := fun x ↦ by
      classical
      ext idx
      refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) idx
      · have hleft : last.leftFactor (z.chain.eval x) (Fin.castAdd w₂ i₁) =
            last₁.leftFactor (prev₁.eval x) i₁ := by
          have heval : A₁.eval (z.chain.eval x) = last₁.affine.eval (prev₁.eval x) := by
            simp [A₁, AffineLayer.eval_comp, z.eval_proj₁]
          have hrow := congrFun heval (Fin.castAdd w₁ i₁)
          simpa [last, combinedAffine, SymNetLayer.leftFactor_apply, AffineLayer.eval_apply,
            Matrix.mulVec, dotProduct] using hrow
        have hright : last.rightFactor (z.chain.eval x) (Fin.castAdd w₂ i₁) =
            last₁.rightFactor (prev₁.eval x) i₁ := by
          have heval : A₁.eval (z.chain.eval x) = last₁.affine.eval (prev₁.eval x) := by
            simp [A₁, AffineLayer.eval_comp, z.eval_proj₁]
          have hrow := congrFun heval (Fin.natAdd w₁ i₁)
          simpa [-Fin.natAdd_eq_addNat, last, combinedAffine, SymNetLayer.rightFactor_apply,
            AffineLayer.eval_apply, Matrix.mulVec, dotProduct] using hrow
        simp only [SymNetChain.eval_snoc, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_add, SymNetLayer.eval_castAdd, SymNetLayer.eval_natAdd, Matrix.of_apply,
          Fin.addCases_left, Fin.addCases_right, one_mul, zero_mul, ite_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
        exact congrArg₂ (· * ·) hleft hright
      · have hz := congrFun (z.eval_proj₁ x) j₁
        simpa [SymNetChain.eval_snoc, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_add, SymNetLayer.eval_natAdd] using hz
    eval_proj₂ := fun x ↦ by
      classical
      ext idx
      refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) idx
      · have hleft : last.leftFactor (z.chain.eval x) (Fin.natAdd w₁ i₂) =
            last₂.leftFactor (prev₂.eval x) i₂ := by
          have heval : A₂.eval (z.chain.eval x) = last₂.affine.eval (prev₂.eval x) := by
            simp [A₂, AffineLayer.eval_comp, z.eval_proj₂]
          have hrow := congrFun heval (Fin.castAdd w₂ i₂)
          simpa [-Fin.natAdd_eq_addNat, last, combinedAffine, SymNetLayer.leftFactor_apply,
            AffineLayer.eval_apply, Matrix.mulVec, dotProduct] using hrow
        have hright : last.rightFactor (z.chain.eval x) (Fin.natAdd w₁ i₂) =
            last₂.rightFactor (prev₂.eval x) i₂ := by
          have heval : A₂.eval (z.chain.eval x) = last₂.affine.eval (prev₂.eval x) := by
            simp [A₂, AffineLayer.eval_comp, z.eval_proj₂]
          have hrow := congrFun heval (Fin.natAdd w₂ i₂)
          simpa [-Fin.natAdd_eq_addNat, last, combinedAffine, SymNetLayer.rightFactor_apply,
            AffineLayer.eval_apply, Matrix.mulVec, dotProduct] using hrow
        simp only [SymNetChain.eval_snoc, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_add, SymNetLayer.eval_castAdd, SymNetLayer.eval_natAdd, Matrix.of_apply,
          Fin.addCases_left, Fin.addCases_right, one_mul, zero_mul, ite_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
        exact congrArg₂ (· * ·) hleft hright
      · have hz := congrFun (z.eval_proj₂ x) j₂
        simpa [SymNetChain.eval_snoc, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_add, SymNetLayer.eval_natAdd] using hz
  }

private def buildChainZip {k m mid₁ mid₂ : ℕ} :
    (c₁ : SymNetChain k m mid₁) → (c₂ : SymNetChain k m mid₂) → ChainZip c₁ c₂
  | .nil, .nil => chainZipNil m
  | .snoc prev₁ last₁, .snoc prev₂ last₂ =>
      chainZipSnoc (buildChainZip prev₁ prev₂) last₁ last₂

/-- Helper transport of a `SymNetChain` along a depth equality. -/
private def castSymNetChain {k₁ k₂ m mid : ℕ} (hk : k₁ = k₂) (c : SymNetChain k₁ m mid) :
    SymNetChain k₂ m mid :=
  hk ▸ c

private lemma eval_castSymNetChain {k₁ k₂ m mid : ℕ} (hk : k₁ = k₂)
    (c : SymNetChain k₁ m mid) (x : Fin m → ℝ) :
    (castSymNetChain hk c).eval x = c.eval x := by
  subst hk
  rfl

/-- Any two `SymNet`s with the same input dimension `m` can be realized over a single shared
`SymNetChain` with separate affine readout layers. -/
private lemma exists_shared_backbone {m n₁ n₂ : ℕ} (net₁ : SymNet m n₁) (net₂ : SymNet m n₂) :
    ∃ (k mid : ℕ) (c : SymNetChain k m mid) (r₁ : AffineLayer mid n₁) (r₂ : AffineLayer mid n₂),
      (∀ x, r₁.eval (c.eval x) = net₁.eval x) ∧ (∀ x, r₂.eval (c.eval x) = net₂.eval x) := by
  let p₁ := padSymNet net₁ (net₂.depth - net₁.depth)
  let p₂ := padSymNet net₂ (net₁.depth - net₂.depth)
  have hdepth : p₁.depth = p₂.depth := by
    simp only [p₁, p₂, depth_padSymNet]
    omega
  let c₂' : SymNetChain p₁.depth m p₂.topDim := castSymNetChain hdepth.symm p₂.layers
  let z := buildChainZip p₁.layers c₂'
  refine ⟨p₁.depth, z.mid, z.chain, p₁.readout.comp z.proj₁, p₂.readout.comp z.proj₂, ?_, ?_⟩
  · intro x
    simp only [AffineLayer.eval_comp, z.eval_proj₁, ← SymNet.eval_apply]
    exact eval_padSymNet net₁ (net₂.depth - net₁.depth) x
  · intro x
    simp only [AffineLayer.eval_comp, z.eval_proj₂]
    rw [eval_castSymNetChain, ← SymNet.eval_apply]
    exact eval_padSymNet net₂ (net₁.depth - net₂.depth) x

/-- Pointwise sum of two scalar `SymNet`-realizable functions is `SymNet`-realizable. -/
theorem IsScalarSymNet.add {m : ℕ} {g₁ g₂ : (Fin m → ℝ) → ℝ}
    (hg₁ : IsScalarSymNet m g₁) (hg₂ : IsScalarSymNet m g₂) :
    IsScalarSymNet m (fun x ↦ g₁ x + g₂ x) := by
  rcases hg₁ with ⟨net₁, h₁⟩
  rcases hg₂ with ⟨net₂, h₂⟩
  rcases exists_shared_backbone net₁ net₂ with ⟨k, mid, c, r₁, r₂, hr₁, hr₂⟩
  refine ⟨{
    depth := k
    topDim := mid
    layers := c
    readout := { weight := r₁.weight + r₂.weight, bias := r₁.bias + r₂.bias }
  }, fun x ↦ ?_⟩
  have e₁ := congrFun (hr₁ x) 0
  have e₂ := congrFun (hr₂ x) 0
  rw [h₁ x] at e₁
  rw [h₂ x] at e₂
  simp only [SymNet.eval_apply, AffineLayer.eval_apply, Matrix.add_mulVec, Pi.add_apply]
    at e₁ e₂ ⊢
  linarith

/-- Scalar multiple of a scalar `SymNet`-realizable function is `SymNet`-realizable. -/
theorem IsScalarSymNet.smul {m : ℕ} (a : ℝ) {g : (Fin m → ℝ) → ℝ}
    (hg : IsScalarSymNet m g) :
    IsScalarSymNet m (fun x ↦ a * g x) := by
  rcases hg with ⟨net, h⟩
  refine ⟨{
    depth := net.depth
    topDim := net.topDim
    layers := net.layers
    readout := { weight := a • net.readout.weight, bias := a • net.readout.bias }
  }, fun x ↦ ?_⟩
  have hx := h x
  simp only [SymNet.eval_apply, AffineLayer.eval_apply, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul] at hx ⊢
  rw [← hx]
  ring

/-- Pointwise product of two scalar `SymNet`-realizable functions is `SymNet`-realizable
(using one additional Hadamard product layer). -/
theorem IsScalarSymNet.mul {m : ℕ} {g₁ g₂ : (Fin m → ℝ) → ℝ}
    (hg₁ : IsScalarSymNet m g₁) (hg₂ : IsScalarSymNet m g₂) :
    IsScalarSymNet m (fun x ↦ g₁ x * g₂ x) := by
  rcases hg₁ with ⟨net₁, h₁⟩
  rcases hg₂ with ⟨net₂, h₂⟩
  rcases exists_shared_backbone net₁ net₂ with ⟨k, mid, c, r₁, r₂, hr₁, hr₂⟩
  let mulLayer : SymNetLayer mid 1 := ⟨{
    weight := Matrix.of fun idx col ↦
      Fin.addCases (fun _ ↦ r₁.weight 0 col) (fun _ ↦ r₂.weight 0 col) idx
    bias := fun idx ↦
      Fin.addCases (fun _ ↦ r₁.bias 0) (fun _ ↦ r₂.bias 0) idx
  }⟩
  refine ⟨{
    depth := k + 1
    topDim := 1 + mid
    layers := c.snoc mulLayer
    readout := {
      weight := Matrix.of fun _ col ↦ Fin.addCases (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) col
      bias := 0
    }
  }, fun x ↦ ?_⟩
  have e₁ := congrFun (hr₁ x) 0
  have e₂ := congrFun (hr₂ x) 0
  rw [h₁ x] at e₁
  rw [h₂ x] at e₂
  have hleft : mulLayer.leftFactor (c.eval x) 0 = g₁ x := by
    simp only [mulLayer, SymNetLayer.leftFactor_apply, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, Fin.addCases_left]
    simpa [AffineLayer.eval_apply, Matrix.mulVec, dotProduct] using e₁
  have hright : mulLayer.rightFactor (c.eval x) 0 = g₂ x := by
    simp only [mulLayer, SymNetLayer.rightFactor_apply, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, Fin.addCases_right]
    simpa [AffineLayer.eval_apply, Matrix.mulVec, dotProduct] using e₂
  simp only [SymNet.eval_apply, SymNetChain.eval_snoc, AffineLayer.eval_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_add, SymNetLayer.eval_castAdd, SymNetLayer.eval_natAdd,
    Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_one, Pi.zero_apply,
    one_mul, zero_mul, Finset.sum_const_zero, add_zero]
  rw [hleft, hright]

/-- Subalgebra of `C(Fin m → ℝ, ℝ)` generated by the `m` coordinate projections. -/
private noncomputable def coordSubalgebra (m : ℕ) : Subalgebra ℝ C(Fin m → ℝ, ℝ) :=
  Algebra.adjoin ℝ (Set.range fun i : Fin m ↦
    (⟨fun x : Fin m → ℝ ↦ x i, continuous_apply i⟩ : C(Fin m → ℝ, ℝ)))

private lemma coordSubalgebra_separatesPoints (m : ℕ) : (coordSubalgebra m).SeparatesPoints := by
  intro x y hxy
  have hne : ∃ i : Fin m, x i ≠ y i := Function.ne_iff.mp hxy
  rcases hne with ⟨i, hi⟩
  let pi : C(Fin m → ℝ, ℝ) := ⟨fun z : Fin m → ℝ ↦ z i, continuous_apply i⟩
  refine ⟨pi, ⟨pi, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩, hi⟩

private lemma isScalarSymNet_of_mem_coordSubalgebra {m : ℕ} {g : C(Fin m → ℝ, ℝ)}
    (hg : g ∈ coordSubalgebra m) : IsScalarSymNet m g := by
  refine Algebra.adjoin_induction
    (fun f hf ↦ ?_) (fun r ↦ ?_) (fun f₁ f₂ _ _ ih₁ ih₂ ↦ ?_) (fun f₁ f₂ _ _ ih₁ ih₂ ↦ ?_) hg
  · rcases hf with ⟨i, rfl⟩
    exact isScalarSymNet_coord m i
  · exact isScalarSymNet_const m r
  · exact ih₁.add ih₂
  · exact ih₁.mul ih₂

/-- Scalar universal approximation of `SymNet`: any continuous function `f : (Fin m → ℝ) → ℝ`
is uniformly approximated within `ε > 0` on any compact subset `K : Set (Fin m → ℝ)` by a
`SymNet m 1`. -/
theorem symNet_scalar_universal_approx {m : ℕ} {K : Set (Fin m → ℝ)} (hK : IsCompact K)
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : SymNet m 1, ∀ x ∈ K, |f x - net.eval x 0| < ε := by
  let fc : C(Fin m → ℝ, ℝ) := ⟨f, hf⟩
  rcases ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (coordSubalgebra_separatesPoints m) fc hK hε with ⟨g, hgA, happrox⟩
  rcases isScalarSymNet_of_mem_coordSubalgebra hgA with ⟨net, hnet⟩
  refine ⟨net, fun x hx ↦ ?_⟩
  have h1 := happrox x hx
  rw [Real.norm_eq_abs, abs_sub_comm] at h1
  simpa [fc, hnet x] using h1

/-- Vector-valued universal approximation of `SymNet` on compact subsets of `Fin m → ℝ`:
for any compact `K : Set (Fin m → ℝ)`, any continuous map `F : (Fin m → ℝ) → (Fin outDim → ℝ)`,
and any `ε > 0`, there exists a `K`-layer `SymNet m outDim` approximating `F` within `ε` in
every coordinate on `K`. -/
theorem symNet_universal_approx_compact {m outDim : ℕ} {K : Set (Fin m → ℝ)} (hK : IsCompact K)
    {F : (Fin m → ℝ) → (Fin outDim → ℝ)} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : SymNet m outDim, ∀ z ∈ K, ∀ i : Fin outDim, |F z i - net.eval z i| < ε := by
  induction outDim with
  | zero =>
    refine ⟨SymNet.ofAffine { weight := 0, bias := 0 }, fun z _ i ↦ Fin.elim0 i⟩
  | succ d ih =>
    have hF_init : Continuous fun z ↦ Fin.init (F z) :=
      continuous_pi fun i ↦ (continuous_apply i.castSucc).comp hF
    have hF_last : Continuous fun z ↦ F z (Fin.last d) :=
      (continuous_apply (Fin.last d)).comp hF
    rcases ih hF_init with ⟨netInit, hinit⟩
    rcases symNet_scalar_universal_approx hK hF_last hε with ⟨netLast, hlast⟩
    rcases exists_shared_backbone netInit netLast with ⟨k, mid, c, rInit, rLast, hrInit, hrLast⟩
    let readoutVec : AffineLayer mid (d + 1) := {
      weight := Matrix.of fun idx col ↦
        Fin.lastCases (rLast.weight 0 col) (fun i ↦ rInit.weight i col) idx
      bias := fun idx ↦
        Fin.lastCases (rLast.bias 0) (fun i ↦ rInit.bias i) idx
    }
    refine ⟨{
      depth := k
      topDim := mid
      layers := c
      readout := readoutVec
    }, fun z hz idx ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) idx
    · have hl := congrFun (hrLast z) 0
      have hrow : readoutVec.eval (c.eval z) (Fin.last d) = rLast.eval (c.eval z) 0 := by
        simp [readoutVec, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
      rw [SymNet.eval_apply, hrow, hl]
      exact hlast z hz
    · have hi := congrFun (hrInit z) i
      have hrow : readoutVec.eval (c.eval z) i.castSucc = rInit.eval (c.eval z) i := by
        simp [readoutVec, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
      rw [SymNet.eval_apply, hrow, hi]
      exact hinit z hz i

/-- Universal approximation theorem for SNODEs (Theorem `\ref{universal}`):
given a spatial dimension `d`, state dimension `ds`, parameter dimension `du`, derivative order
`q`, compact spatial domain `Ω : Set (Fin d → ℝ)`, time horizon `T : ℝ`, continuous right-hand
side `F : (Fin (symNetInputDim d ds du q) → ℝ) → (Fin ds → ℝ)` on the `q`-jet dictionary `L_1`,
and any compact family `𝒞 : Set α` of parameter-solution configurations whose `q`-jet dictionary
evaluation `jetMap : α × (Fin d → ℝ) × ℝ → (Fin (symNetInputDim d ds du q) → ℝ)` is jointly
continuous on `𝒞 ×ˢ Ω ×ˢ Set.Icc 0 T`, for every `ε > 0` there exist positive depth `K`,
`K` symbolic multiplication layers `(W_k, b_k)_{k=1}^K`, and readout `(W_{K+1}, b_{K+1})`
(with `1 ≤ net.depth`) such that
`|F (jetMap (p, x, t)) i - net.eval (jetMap (p, x, t)) i| < ε`
for all `p ∈ 𝒞`, `x ∈ Ω`, `t ∈ [0, T]`, and `i : Fin ds`. -/
theorem snode_universal_approximation {α : Type*} [TopologicalSpace α]
    {d ds du q : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsCompact Ω) (T : ℝ)
    {𝒞 : Set α} (h𝒞 : IsCompact 𝒞)
    {jetMap : α × (Fin d → ℝ) × ℝ → (Fin (symNetInputDim d ds du q) → ℝ)}
    (hjet : ContinuousOn jetMap (𝒞 ×ˢ Ω ×ˢ Set.Icc 0 T))
    {F : (Fin (symNetInputDim d ds du q) → ℝ) → (Fin ds → ℝ)} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ net : SymNet (symNetInputDim d ds du q) ds,
      1 ≤ net.depth ∧
      ∀ p ∈ 𝒞, ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin ds,
        |F (jetMap (p, x, t)) i - net.eval (jetMap (p, x, t)) i| < ε := by
  have hprod : IsCompact (𝒞 ×ˢ Ω ×ˢ Set.Icc 0 T) :=
    h𝒞.prod (hΩ.prod isCompact_Icc)
  have himg : IsCompact (jetMap '' (𝒞 ×ˢ Ω ×ˢ Set.Icc 0 T)) :=
    hprod.image_of_continuousOn hjet
  rcases symNet_universal_approx_compact himg hF hε with ⟨net₀, happrox⟩
  refine ⟨net₀.extendZero 0, ?_, ?_⟩
  · simp [SymNet.depth_extendZero]
  · intro p hp x hx t ht i
    rw [SymNet.eval_extendZero]
    exact happrox (jetMap (p, x, t)) ⟨(p, x, t), ⟨hp, hx, ht⟩, rfl⟩ i

end Papers.arxiv_2503_08059
