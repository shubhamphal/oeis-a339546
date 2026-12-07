module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section


set_option maxSynthPendingDepth 3
namespace OeisA339546

open Filter MeasureTheory

/-- A finite set of `n` distinct points on the unit sphere in `R^3`. -/
def IsInscribedPointSet (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin 3))) : Prop :=
  S.card = n ∧ ∀ x ∈ S, ‖x‖ = 1

/-- Three-dimensional Euclidean volume of the convex hull of a finite point set `S` in `R^3`. -/
noncomputable def polyVolume (S : Finset (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  (volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))))).toReal

/-- Three-dimensional Euclidean volume `4 * pi / 3` of the unit ball in `R^3`. -/
noncomputable def unitBallVolume : ℝ :=
  4 * Real.pi / 3

/-- Volume deficit `4 * pi / 3 - polyVolume S` between the unit ball and `convexHull R S`. -/
noncomputable def volumeDeficit (S : Finset (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  unitBallVolume - polyVolume S

/-- Leading Fejes Toth-Gruber asymptotic volume-deficit constant `4 * pi ^ 2 / sqrt 3`. -/
noncomputable def fejesTothConstant : ℝ :=
  4 * Real.pi ^ 2 / Real.sqrt 3

/-- Ideal equilateral edge-length scale `sqrt (8 * pi / (sqrt 3 * n))` on the unit sphere. -/
noncomputable def hexEdgeScale (n : ℕ) : ℝ :=
  Real.sqrt (8 * Real.pi / (Real.sqrt 3 * (n : ℝ)))

/-- An `n`-point subset of the unit sphere whose convex hull attains the maximum volume among all
`n`-point subsets of the unit sphere. -/
def IsMaxVolumeInscribed (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsInscribedPointSet n S ∧
    ∀ T : Finset (EuclideanSpace ℝ (Fin 3)), IsInscribedPointSet n T → polyVolume T ≤ polyVolume S

/-- Two distinct vertices `x, y` form an exposed 1-face (edge) of `convexHull R S` when a closed
half-space contains `S` and meets `S` precisely in `{x, y}`. -/
def IsExposedEdge (S : Finset (EuclideanSpace ℝ (Fin 3)))
    (x y : EuclideanSpace ℝ (Fin 3)) : Prop :=
  x ≠ y ∧ ∃ u : EuclideanSpace ℝ (Fin 3), ∃ c : ℝ,
    inner ℝ u x = c ∧ inner ℝ u y = c ∧
      ∀ z ∈ S, z ≠ x → z ≠ y → inner ℝ u z < c

/-- The 1-skeleton graph of `convexHull R S` on vertex set `S`. -/
def oneSkeleton (S : Finset (EuclideanSpace ℝ (Fin 3))) : SimpleGraph S where
  Adj x y := IsExposedEdge S x.1 y.1
  symm := ⟨fun _ _ h =>
    ⟨h.1.symm, let ⟨u, c, hx, hy, hz⟩ := h.2
      ⟨u, c, hy, hx, fun z hzs hzy hzx => hz z hzs hzx hzy⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Degree (valence) of a vertex `u` in a finite simple graph `G`. -/
noncomputable def vertexDegree {V : Type} [Fintype V] (G : SimpleGraph V) (u : V) : ℕ :=
  Set.ncard {v : V | G.Adj u v}

/-- Minimum vertex valence of a finite simple graph `G`. -/
noncomputable def minValence {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf (vertexDegree G '' Set.univ)

/-- Number of vertices attaining the minimum valence of a finite simple graph `G`. -/
noncomputable def minValenceCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Set.ncard {u : V | vertexDegree G u = minValence G}

/-- Vertex 3-connectivity of a finite simple graph `G`: `G` has at least `4` vertices and remains
connected after removing any set `R` of at most `2` vertices. -/
def IsThreeConnected {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧
    ∀ R : Finset V, R.card ≤ 2 →
      ∀ u v : V, u ∉ R → v ∉ R →
        Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∉ R ∧ b ∉ R) u v

/-- A 3-connected planar triangulation on a finite vertex set `V`, presented via a genus-0
oriented triangular rotation system (all facial walks are 3-cycles, the rotation around every
vertex is a single cyclic orbit, and Euler's relation `2 |E| + 12 = 6 |V|` holds). -/
def IsThreeConnectedPlanarTriangulation {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsThreeConnected G ∧
    ∃ next : ∀ u v : V, G.Adj u v → V,
      (∀ u v : V, ∀ h : G.Adj u v,
        ∃ hvw : G.Adj v (next u v h), ∃ hwu : G.Adj (next u v h) u,
          next v (next u v h) hvw = u ∧ next (next u v h) u hwu = v) ∧
      (∀ u v₁ v₂ : V, G.Adj u v₁ → G.Adj u v₂ →
        Relation.ReflTransGen
          (fun a b => ∃ h : G.Adj u a, next a u h.symm = b) v₁ v₂) ∧
      (∑ u : V, vertexDegree G u) + 12 = 6 * Fintype.card V

/-- The extremal minimum-valence property of OEIS A339546: among all 3-connected planar
triangulations on `|V|` vertices, `G` maximizes the minimum vertex valence and, subject to that
maximum, minimizes the number of vertices attaining it. -/
def HasExtremalMinValence {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsThreeConnectedPlanarTriangulation G ∧
    ∀ H : SimpleGraph (Fin (Fintype.card V)), IsThreeConnectedPlanarTriangulation H →
      minValence H ≤ minValence G ∧
        (minValence H = minValence G → minValenceCount G ≤ minValenceCount H)

/-- A medial 3-connected planar triangulation in the sense of Goldberg, Grace, Berman-Hanes, and
OEIS A081621: every vertex degree equals the floor or ceiling of the Euler average degree
`6 - 12 / |V|` (so all degrees lie in `{5, 6}` when `|V| = 12` or `|V| >= 13`). -/
def IsMedialTriangulation {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsThreeConnectedPlanarTriangulation G ∧
    ∀ u : V,
      (6 * Fintype.card V - 12) / Fintype.card V ≤ vertexDegree G u ∧
        vertexDegree G u ≤ (6 * Fintype.card V - 13) / Fintype.card V + 1

/-- Total count of non-6-valent topological defects in a finite simple graph `G`. -/
noncomputable def nonHexDefectCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Set.ncard {u : V | vertexDegree G u ≠ 6}

/-- Count of positively curved defects (vertices of valence at most `5`) in `G`. -/
noncomputable def lowValenceDefectCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Set.ncard {u : V | vertexDegree G u ≤ 5}

/-- Count of negatively curved defects (vertices of valence at least `7`) in `G`. -/
noncomputable def highValenceDefectCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Set.ncard {u : V | 7 ≤ vertexDegree G u}

/-- Graph distance from the origin in the triangular lattice `Z^2` with edges `(+-1, 0)`,
`(0, +-1)`, and `(+-1, +-1)`. -/
def hexNorm (u : ℤ × ℤ) : ℕ :=
  if 0 ≤ u.1 * u.2 then max u.1.natAbs u.2.natAbs else u.1.natAbs + u.2.natAbs

/-- Finite hexagonal ball `H_R` of graph radius `R` around `(0, 0)` in the triangular lattice. -/
noncomputable def hexBall (R : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
    (fun u => hexNorm u ≤ R)

/-- Six-neighbor adjacency relation of the planar triangular lattice on `Z^2`. -/
def HexAdj (u v : ℤ × ℤ) : Prop :=
  hexNorm (v.1 - u.1, v.2 - u.2) = 1

/-- Positively oriented unit lattice triangles `(u, v, w)` of the triangular lattice. -/
def IsHexPosTriangle (u v w : ℤ × ℤ) : Prop :=
  (v = (u.1 + 1, u.2) ∧ w = (u.1 + 1, u.2 + 1)) ∨
    (v = (u.1 + 1, u.2 + 1) ∧ w = (u.1, u.2 + 1))

/-- Three-dimensional Euclidean scalar triple product `det (a, b, c)`. -/
def tripleProduct (a b c : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
    a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

/-- Orientation-preserving discrete map from the hexagonal ball `H_R` into the unit sphere `S^2`:
every vertex in `H_R` maps to `S^2` and every positively oriented unit triangle in `H_R` has
strictly positive scalar triple product (outward spherical orientation). -/
def IsOrientedHexSphereMap (R : ℕ) (p : ℤ × ℤ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ u ∈ hexBall R, ‖p u‖ = 1) ∧
    ∀ u ∈ hexBall R, ∀ v ∈ hexBall R, ∀ w ∈ hexBall R,
      IsHexPosTriangle u v w → 0 < tripleProduct (p u) (p v) (p w)

/-- Discrete quadratic edge-strain energy `(1 / 2) * sum (||p u - p v|| / s - 1) ^ 2` over all
ordered adjacent pairs in `hexBall R` at target edge length `s`. -/
noncomputable def hexStrainEnergy (R : ℕ) (s : ℝ)
    (p : ℤ × ℤ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ∑ u ∈ hexBall R, ∑ v ∈ hexBall R,
    if u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2) then
      if hexNorm (v.1 - u.1, v.2 - u.2) = 1 then (‖p u - p v‖ / s - 1) ^ 2 else 0
    else 0


/-- Euler valence consequences for any 3-connected planar triangulation `G`: the minimum valence
is at most `5`; when it equals `5`, at least `12` vertices have valence `5`, with equality if and
only if every vertex of `G` has valence `5` or `6`. -/
theorem euler_minValence_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : IsThreeConnectedPlanarTriangulation G) :
    minValence G ≤ 5 ∧
      (minValence G = 5 →
        12 ≤ minValenceCount G ∧
          (minValenceCount G = 12 ↔ ∀ u : V, vertexDegree G u = 5 ∨ vertexDegree G u = 6)) := by
  sorry

/-- Existence of a medial 3-connected planar triangulation on `n` vertices (achieving minimum
valence `5` and exactly `12` degree-`5` vertices) for `n = 12` and every `n >= 14`
(Goldberg-Grace-Berman-Hanes; `n = 13` is the sole classical non-existence exception). -/
theorem exists_medial_triangulation (n : ℕ) (hn : n = 12 ∨ 14 ≤ n) :
    ∃ H : SimpleGraph (Fin n),
      IsMedialTriangulation H ∧ minValence H = 5 ∧ minValenceCount H = 12 := by
  sorry

/-- Exact equivalence between Hugo Pfoertner's OEIS A339546 extremal minimum-valence condition and
Goldberg-Grace-Berman-Hanes mediality (OEIS A081621) for `|V| = 12` and all `|V| >= 14`. -/
theorem hasExtremalMinValence_iff_isMedial {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 12 ∨ 14 ≤ Fintype.card V) :
    HasExtremalMinValence G ↔ IsMedialTriangulation G := by
  sorry

/-- Seam-free two-scale Voronoi-Delone `A_2` radial-projection upper bound: for every `n >= 4`,
there exists an `n`-point subset `T` of the unit sphere whose convex hull satisfies
`volumeDeficit T <= fejesTothConstant / n + C_up / n ^ (4 / 3)` with a universal constant
`C_up > 0`. -/
theorem exists_inscribed_volumeDeficit_upper_bound :
    ∃ C_up : ℝ, 0 < C_up ∧
      ∀ n : ℕ, 4 ≤ n →
        ∃ T : Finset (EuclideanSpace ℝ (Fin 3)),
          IsInscribedPointSet n T ∧
            volumeDeficit T ≤ fejesTothConstant / (n : ℝ) + C_up / (n : ℝ) ^ ((4 : ℝ) / 3) := by
  sorry

/-- For every `n >= 4`, there exists an `n`-point subset of the unit sphere attaining the maximum
convex-hull volume among all `n`-point subsets of the unit sphere, and its volume is strictly
positive. -/
theorem exists_maxVolumeInscribed (n : ℕ) (hn : 4 ≤ n) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 3)), IsMaxVolumeInscribed n S ∧ 0 < polyVolume S := by
  sorry

/-- For every `n >= 4` and every maximum-volume `n`-point inscribed set `S`, the 1-skeleton
`oneSkeleton S` of `convexHull R S` is a 3-connected planar triangulation (Berman-Hanes
simpliciality, Balinski 3-connectivity, and genus-0 triangular rotation system). -/
theorem maxVolumeInscribed_oneSkeleton_planarTriangulation (n : ℕ) (hn : 4 ≤ n)
    (S : Finset (EuclideanSpace ℝ (Fin 3))) (hS : IsMaxVolumeInscribed n S) :
    IsThreeConnectedPlanarTriangulation (oneSkeleton S) := by
  sorry

open Classical in
/-- Quantitative coercive Fejes Toth lower bound on the volume deficit of any maximum-volume
inscribed `n`-vertex polyhedron (`n >= 4`), controlling the sum of squared relative edge-length
deviations from `hexEdgeScale n` across all directed `1`-skeleton edges up to `O(1 / n^2)`. -/
theorem maxVolumeInscribed_coercive_volumeDeficit_lower_bound :
    ∃ c_str C_rem : ℝ, 0 < c_str ∧ 0 < C_rem ∧
      ∀ n : ℕ, 4 ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S →
        fejesTothConstant / (n : ℝ) +
          (c_str / (n : ℝ) ^ 2) *
            (∑ u : S, ∑ v ∈ Finset.univ.filter (fun v : S => (oneSkeleton S).Adj u v),
              (‖u.1 - v.1‖ / hexEdgeScale n - 1) ^ 2) -
          C_rem / (n : ℝ) ^ 2 ≤ volumeDeficit S := by
  sorry

/-- Quantitative two-sided Fejes Toth asymptotic for the volume deficit of every maximum-volume
inscribed `n`-vertex polyhedron (`n >= 4`), with error `O(1 / n^(4/3))`. -/
theorem maxVolumeInscribed_fejesToth_asymptotic :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 4 ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S →
        |volumeDeficit S - fejesTothConstant / (n : ℝ)| ≤ C / (n : ℝ) ^ ((4 : ℝ) / 3) := by
  sorry

/-- Quantitative nonlinear discrete Gauss Theorema Egregium on the hexagonal lattice ball `H_R`:
every orientation-preserving discrete map `p : H_R -> S^2` whose lattice edges have length at most
`M * s` at reference scale `s > 0` (with `1 <= M <= R ^ 2 * s / 10 ^ 6` and `M * R * s <= 1 / 400`)
incurs quadratic edge-strain energy at least `10 ^ (-13) * R ^ 6 * s ^ 4`. -/
theorem discrete_gauss_theorema_egregium {R : ℕ} {s M : ℝ}
    {p : ℤ × ℤ → EuclideanSpace ℝ (Fin 3)}
    (hs : 0 < s) (hM : 1 ≤ M) (hMR : M ≤ (R : ℝ) ^ 2 * s / 10 ^ 6)
    (hMRs : M * (R : ℝ) * s ≤ 1 / 400)
    (hp : IsOrientedHexSphereMap R p)
    (hlip : ∀ u ∈ hexBall R, ∀ v ∈ hexBall R, HexAdj u v → ‖p u - p v‖ ≤ M * s) :
    (1 / 10 ^ 13 : ℝ) * (R : ℝ) ^ 6 * s ^ 4 ≤ hexStrainEnergy R s p := by
  sorry

/-- Defect-controlled elastic volume-deficit lower bound for maximum-volume inscribed `n`-vertex
polyhedra: whenever the total non-hexagonal defect count `K` is at most `c_0 * n^(1/6)`, the
volume deficit exceeds `fejesTothConstant / n` by at least `c_el / (n * max(1, K)^2) - C_rem / n^2`,
driven by discrete Gauss curvature strain on `max(1, K)` disjoint defect-free hexagonal patches. -/
theorem maxVolumeInscribed_defect_energy_lower_bound :
    ∃ c₀ c_el C_rem : ℝ, ∃ N₀ : ℕ,
      0 < c₀ ∧ 0 < c_el ∧ 0 < C_rem ∧ 4 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S →
        (nonHexDefectCount (oneSkeleton S) : ℝ) ≤ c₀ * (n : ℝ) ^ ((1 : ℝ) / 6) →
        fejesTothConstant / (n : ℝ) +
          c_el / ((n : ℝ) * ((max 1 (nonHexDefectCount (oneSkeleton S)) : ℕ) : ℝ) ^ 2) -
          C_rem / (n : ℝ) ^ 2 ≤ volumeDeficit S := by
  sorry

/-- Quantitative Bowick-Nelson-Travesset defect-scar lower bound: the 1-skeleton of every
maximum-volume inscribed `n`-vertex polyhedron (`n >= N_0`) has at least `c * n^(1/6)` vertices
of degree different from `6`. -/
theorem maxVolumeInscribed_nonHexDefect_lower_bound :
    ∃ c : ℝ, ∃ N₀ : ℕ, 0 < c ∧ 4 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S →
        c * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ (nonHexDefectCount (oneSkeleton S) : ℝ) := by
  sorry

/-- Two-sided Bowick-Nelson-Travesset defect-scar bounds: for all sufficiently large `n`, every
maximum-volume inscribed `n`-vertex polyhedron simultaneously contains at least `c_low * n^(1/6)`
vertices of valence `<= 5` and at least `c_high * n^(1/6)` vertices of valence `>= 7`. -/
theorem maxVolumeInscribed_two_sided_defect_scars :
    ∃ c_low c_high : ℝ, ∃ N₀ : ℕ, 0 < c_low ∧ 0 < c_high ∧ 4 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S →
        c_low * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ (lowValenceDefectCount (oneSkeleton S) : ℝ) ∧
        c_high * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ (highValenceDefectCount (oneSkeleton S) : ℝ) := by
  sorry

/-- Disproof of the Goldberg-Grace-Berman-Hanes mediality conjecture (OEIS A081621): for every
sufficiently large `n`, no maximum-volume `n`-vertex polyhedron inscribed in the unit sphere has
a medial `1`-skeleton triangulation. -/
theorem eventually_not_isMedialTriangulation_maxVolumeInscribed :
    ∃ N₀ : ℕ, 14 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S → ¬ IsMedialTriangulation (oneSkeleton S) := by
  sorry

/-- Strong asymptotic disproof of Hugo Pfoertner's OEIS A339546 conjecture: for every sufficiently
large `n`, no maximum-volume `n`-vertex polyhedron inscribed in the unit sphere satisfies the
extremal minimum-valence property `HasExtremalMinValence`. -/
theorem eventually_not_hasExtremalMinValence_maxVolumeInscribed :
    ∃ N₀ : ℕ, 14 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S → ¬ HasExtremalMinValence (oneSkeleton S) := by
  sorry

/-- Refutation of Hugo Pfoertner's universal OEIS A339546 conjecture on the minimum-valence
extremality of maximum-volume inscribed polyhedra. -/
theorem not_forall_maxVolumeInscribed_hasExtremalMinValence :
    ¬ (∀ n : ℕ, 4 ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S → HasExtremalMinValence (oneSkeleton S)) := by
  sorry

end OeisA339546

end
