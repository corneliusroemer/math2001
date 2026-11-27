.. _products:

Product types
-------------

.. _obtain_product:

Example
~~~~~~~

.. admonition:: Problem

   Consider the function :math:`q:\mathbb{Z}\to\mathbb{Z}^2` defined by, :math:`q(m)=(m + 1, 2 - m)`.
   Show that :math:`q` is

   1. injective;
   2. not surjective.

.. admonition:: Solution

   1. Let :math:`m_1` and :math:`m_2` be integers and suppose that :math:`q(m_1)=q(m_2)`.  Then
      by definition

      .. math::

         (m_1+1,2-m_1)=(m_2+1,2-m_2),

      so :math:`m_1+1=m_2+1` and :math:`2-m_1=2-m_2`, so :math:`m_1=m_2`.

   2. We will show that there exists :math:`(a,b)` in :math:`\mathbb{Z}^2` such that for all
      integers :math:`m`, :math:`q(m)\ne(a,b)`.  Indeed, we will show that :math:`(0,1)` has this
      property.  Suppose that :math:`m` were an integer with :math:`q(m)=(0,1)`.  Then by definition

      .. math::

         (m+1,2-m)=(0,1),

      so :math:`m+1=0` and :math:`2-m=1`, hence

      .. math::

         1&=(m+1)+(2-m)-2\\
         &=0+1-2\\
         &=-1,

      contradiction.

To write these proofs in Lean, notice the use of the tactic ``obtain`` in the injectivity problem to
convert the hypothesis of an equality in a product type,

.. code-block:: text

   hm : (m1 + 1, 2 - m1) = (m2 + 1, 2 - m2)

to two hypotheses of equality in the two components of the product:

.. code-block:: text

   hm' : m1 + 1 = m2 + 1
   hm'' : 2 - m1 = 2 - m2

This is consistent with how you should think about equality in a product type: two ordered pairs are
equal if the two left parts are equal *and* the two right parts are equal.  So we use the same
tactic, with the same syntax, as for the logical operator "and".

.. code-block:: lean

   def q (m : ℤ) : ℤ × ℤ := (m + 1, 2 - m)

   example : Injective q := by
     dsimp [Injective]
     intro m1 m2 hm
     dsimp [q] at hm
     obtain ⟨hm', hm''⟩ := hm
     addarith [hm']

The tactic ``obtain`` is used similarly in the non-surjectivity problem to break down the hypothesis
of equality in a product type

.. code-block:: text

   hm : (m + 1, 2 - m) = (0, 1)

which arises in that problem.

.. code-block:: lean

   example : ¬ Surjective q := by
     dsimp [Surjective]
     push_neg
     use (0, 1)
     intro m hm
     dsimp [q] at hm
     obtain ⟨hm1, hm2⟩ := hm
     have H : 1 = -1 := by addarith [hm1, hm2]
     numbers at H

.. _standard_plane_bij:

Example
~~~~~~~

.. admonition:: Problem

   Consider the function :math:`(m,n)\mapsto (m + n, m + 2n)` from :math:`\mathbb{Z}^2` to
   :math:`\mathbb{Z}^2`.
   Show that this function is bijective.

Usually, the most efficient way to prove a function is bijective is to produce an inverse for it.
This is enough because of the theorem we proved in :numref:`Example %s <bijective_iff_inverse>`.
Coming up with this inverse is something you should do in rough work, probably on paper rather than
in Lean.  For example, in this problem, you can set up an equation in :math:`(a,b)` which the
inverse has to satisfy:

.. math::

   (a,b)=(m+n, m+2n)

and simplify to a system of integer equations, and then solve for :math:`m` and :math:`n`:

.. math::

   a&=m+n\\
   b&=m+2n\\
   b-a&=(m+2n)-(m+n)\\
   &=n\\
   n&=b-a\\
   a&=m+n\\
   &=m+(b-a)\\
   a-(b-a)&=m\\
   2a-b&=m\\
   m&=2a-b

to conclude that a good candidate for the inverse is the function
:math:`(a,b)\mapsto (2a-b, b-a)` from :math:`\mathbb{Z}^2` to :math:`\mathbb{Z}^2`.  But this rough
work does not get included in the write-up, either on paper or in Lean.  Instead, just produce the
inverse out of a hat, and check that it works.

.. admonition:: Solution

   By :numref:`Example %s <bijective_iff_inverse>` it suffices to show that this function has an
   inverse.  We will show that the function :math:`(a,b)\mapsto (2a-b, b-a)` is inverse to this
   function.

   Firstly, for any :math:`(m,n)` in :math:`\mathbb{Z}^2`, we have that

   .. math::

      \left(2 (m + n) - (m + 2 n), (m + 2 n) - (m + n)\right) = (m, n).

   Secondly, for any :math:`(a,b)` in :math:`\mathbb{Z}^2`, we have that

   .. math::

      \left((2  a - b) + (b - a), (2  a - b) + 2  (b - a)\right) = (a, b).

In Lean, note

* the lemma ``bijective_iff_exists_inverse``, which is the Lean name for the theorem from
  :numref:`Example %s <bijective_iff_inverse>`;
* the use of the tactic ``ext`` (recall :numref:`Example %s <ext>`) to show that two functions
  are equal by showing that they are equal on arbitrary input.

.. code-block:: lean

   example : Bijective (fun ((m, n) : ℤ × ℤ) ↦ (m + n, m + 2 * n)) := by
     rw [bijective_iff_exists_inverse]
     use fun (a, b) ↦ (2 * a - b, b - a)
     constructor
     · ext ⟨m, n⟩
       dsimp
       ring
     · ext ⟨a, b⟩
       dsimp
       ring

Example
~~~~~~~

The ideas of :numref:`Example %s <standard_plane_bij>` can be adapted fairly flexibly, particularly
over the rationals and over the reals.  Try this one yourself.

.. admonition:: Problem

   Consider the function :math:`(m,n)\mapsto (m + n, m - n)` from :math:`\mathbb{R}^2` to
   :math:`\mathbb{R}^2`.
   Show that this function is bijective.

.. code-block:: lean

   example : Bijective (fun ((m, n) : ℝ × ℝ) ↦ (m + n, m - n)) := by
     sorry

But over the integers, complications can ensue.  You'll find that the inverse you come up with for
the previous example involves a division, which works fine over :math:`\mathbb{R}` but doesn't work
over :math:`\mathbb{Z}`.  And in fact in this case the function is *not* bijective as a map from
:math:`\mathbb{Z}^2` to :math:`\mathbb{Z}^2`.

.. admonition:: Problem

   Consider the function :math:`(m,n)\mapsto (m + n, m - n)` from :math:`\mathbb{Z}^2` to
   :math:`\mathbb{Z}^2`.
   Show that this function is not bijective.

.. admonition:: Solution

   We will show that the function is not surjective.  In fact, we will show that for all
   :math:`(m,n)` in :math:`\mathbb{Z}^2`, it is not true that :math:`(m + n, m - n)=(0,1)`.  So let
   :math:`(m,n)` be in :math:`\mathbb{Z}^2` and suppose that :math:`(m + n, m - n)=(0,1)`.  Then
   :math:`m+n=0` and :math:`m-n=1`, so

   .. math::

      0&\equiv 2m\mod 2\\
      &=(m-n)+(m+n)\\
      &=1+0\\
      &=1,

   contradiction.

The last part of the problem could play out in several different ways.  The hypotheses :math:`m+n=0`
and :math:`m-n=1` are pretty clearly contradictory (for integers), so there are several variant ways
you could produce the contradiction instead of the numeric contradiction :math:`0\equiv 1\mod 2`
which I produced here.

.. code-block:: lean

   example : ¬ Bijective (fun ((m, n) : ℤ × ℤ) ↦ (m + n, m - n)) := by
     dsimp [Bijective, Injective, Surjective]
     push_neg
     right
     use (0, 1)
     intro (m, n) h
     dsimp at h
     obtain ⟨h1, h2⟩ := h
     have :=
     calc 0 ≡ 2 * m [ZMOD 2] := by extra
       _ = (m - n) + (m + n) := by ring
       _ = 1 + 0 := by rw [h1, h2]
       _ = 1 := by numbers
     numbers at this

.. _injective_r2_r3:

Example
~~~~~~~

.. admonition:: Problem

   Consider the function :math:`(x,y)\mapsto (x+y,x-y, y)` from  :math:`\mathbb{R}^2` to
   :math:`\mathbb{R}^3`. Show that this function is injective.

.. admonition:: Solution

   Let :math:`(x_1,y_1)` and :math:`(x_2,y_2)` be points in :math:`\mathbb{R}^2` and suppose that

   .. math::

      (x_1+y_1,x_1-y_1, y_1)=(x_2+y_2,x_2-y_2, y_2).

   Then, inspecting co-ordinate by co-ordinate, we have that

   .. math::

      x_1+y_1&=x_2+y_2\\
      x_1-y_1&=x_2-y_2\\
      y_1&=y_2

   Subtracting the third equation from the first, we also have that :math:`x_1=x_2`.  So
   :math:`(x_1,y_1)=(x_2,y_2)`.

In Lean, note the use of the tactic ``constructor`` to reduce a goal of equality in a product type,

.. code-block:: text

   ⊢ (x1, y1) = (x2, y2)

to two simpler goals, one for each co-ordinate:

.. code-block:: text

   ⊢ x1 = x2
   ⊢ y1 = y2

As with the use of ``obtain`` for hypotheses of equality in a product type  (recall
:numref:`Example %s <obtain_product>`), the point is that an equality in a product type is
effectively an "and" statement about equality in the first and the second co-ordinates.

.. code-block:: lean

   example : Injective (fun ((x, y) : ℝ × ℝ) ↦ (x + y, x - y, y)) := by
     intro (x1, y1) (x2, y2) h
     dsimp at h
     obtain ⟨h, h', hy⟩ := h
     constructor
     · addarith [h, hy]
     · apply hy

Example
~~~~~~~

.. admonition:: Problem

   Consider the function :math:`(x,y)\mapsto x + y` from :math:`\mathbb{R}^2` to :math:`\mathbb{R}`.
   Show that this function is

   1. not injective;
   2. surjective.

.. admonition:: Solution

   1. We will show that there exist points :math:`(x_1,y_1)` and :math:`(x_2,y_2)` in
   :math:`\mathbb{R}^2` such that :math:`x_1+y_1=x_2+y_2` and :math:`(x_1,y_1)\ne (x_2,y_2)`.
   Indeed, consider the points :math:`(0,0)` and :math:`(1,-1)`.  We have that :math:`0+0=1+-1` and
   :math:`(0,0)\ne (1,-1)`.

   2. Let :math:`a` be a real number.  We must show that there exists a point :math:`(x,y)` in
   :math:`\mathbb{R}^2` such that :math:`x+y=a`. Indeed, :math:`a+0=a`, so :math:`(a,0)` has this
   property.

.. code-block:: lean

   example : ¬ Injective (fun ((x, y) : ℝ × ℝ) ↦ x + y) := by
     dsimp [Injective]
     push_neg
     use (0, 0), (1, -1)
     dsimp
     constructor
     · numbers
     · numbers

   example : Surjective (fun ((x, y) : ℝ × ℝ) ↦ x + y) := by
     intro a
     use (a, 0)
     dsimp
     ring

Example
~~~~~~~

.. admonition:: Problem

   Consider the function :math:`(m,n)\mapsto 5m+8n` from :math:`\mathbb{Z}^2` to :math:`\mathbb{Z}`.
   Show that this function is

   1. not injective;
   2. surjective.

.. admonition:: Solution

   1. We will show that there exist pairs :math:`(m_1,n_1)` and :math:`(m_2,n_2)` in
   :math:`\mathbb{Z}^2` such that :math:`5m_1+8n_1=5m_2+8n_2` and :math:`(m_1,n_1)\ne (m_2,n_2)`.
   Indeed, consider the pairs :math:`(0,0)` and :math:`(8,-5)`.  We have that
   :math:`5\cdot 0+8\cdot 0=5\cdot 8+8\cdot -5` and
   :math:`(0,0)\ne (8,-5)`.

   2. Let :math:`a` be an integer.  We must show that there exists a pair :math:`(m,n)` in
   :math:`\mathbb{Z}^2` such that :math:`5m+8n=a`. Indeed, :math:`5(-3a)+8(2a)=a`, so
   :math:`(-3a,2a)` has this property.

(Where did the idea for the -3 and the 2 come from in the second part of this proof?  Compare with
:numref:`Example %s <bezout_prob1>` and :numref:`Example %s <bezout_prob3>`.)

.. code-block:: lean

   example : ¬ Injective (fun ((m, n) : ℤ × ℤ) ↦ 5 * m + 8 * n) := by
     dsimp [Injective]
     push_neg
     use (0, 0), (8, -5)
     constructor
     · numbers
     · numbers

   example : Surjective (fun ((m, n) : ℤ × ℤ) ↦ 5 * m + 8 * n) := by
     intro a
     use (-3 * a, 2 * a)
     dsimp
     ring

Example
~~~~~~~

.. admonition:: Problem

   Consider the function :math:`(m,n)\mapsto 5m+10n` from :math:`\mathbb{Z}^2` to :math:`\mathbb{Z}`.
   Show that this function is

   1. not injective;
   2. not surjective.

We leave the non-injectivity proof as an exercise; it is similar to that in the previous two problems.

.. admonition:: Solution

   (Non-surjectivity) We will show that there exists an integer :math:`x` such that for all pairs :math:`(m,n)`
   of integers, :math:`5m+10n\ne x`.  Indeed, let us show that 1 has this property.  Let
   :math:`(m,n)` be a pair of integers and suppose that :math:`5m+10n=1`.  Then

   .. math::

      0 &\equiv 5(m+2n)\mod 5\\
      &=5m+10n\\
      &=1,

   contradiction.

.. code-block:: lean

   example : ¬ Injective (fun ((m, n) : ℤ × ℤ) ↦ 5 * m + 10 * n) := by
     sorry

   example : ¬ Surjective (fun ((m, n) : ℤ × ℤ) ↦ 5 * m + 10 * n) := by
     dsimp [Surjective]
     push_neg
     use 1
     intro (m, n) h
     dsimp at h
     have :=
     calc 0 ≡ 5 * (m + 2 * n) [ZMOD 5] := by extra
       _ = 5 * m + 10 * n := by ring
       _ = 1 := h
     numbers at this

Example
~~~~~~~

.. admonition:: Problem

   Consider the function :math:`g:\mathbb{R}^2\to \mathbb{R}^2` defined by,
   :math:`g(x,y)=(y,x)`.  Show that :math:`g\circ g=\operatorname{Id}_{\mathbb{R}^2}`.

.. admonition:: Solution

   Let :math:`(x,y)` be a point in :math:`\mathbb{R}^2`.  Then

   .. math::

      g(g(x,y))&=g(y,x)\\
      &=(x,y).

.. code-block:: lean

   def g : ℝ × ℝ → ℝ × ℝ
     | (x, y) => (y, x)

   example : g ∘ g = id := by
     ext ⟨x, y⟩
     dsimp [g]

Example
~~~~~~~

.. admonition:: Theorem

   There exists a bijection from :math:`\mathbb{N}^2` to :math:`\mathbb{N}`.

First recall the sequence :math:`A_n` from :numref:`Example %s <triangle>`; we prove a lemma about
it.

.. code-block:: lean

   def A : ℕ → ℕ
     | 0 => 0
     | n + 1 => A n + n + 1

   theorem A_mono {n m : ℕ} (h : n ≤ m) : A n ≤ A m := by
     induction_from_starting_point m, h with k hk IH
     · extra
     · calc A n ≤ A k := IH
         _ ≤ A k + (k + 1) := by extra
         _ = A k + k + 1 := by ring
         _ = A (k + 1) := by rw [A]

And a corollary, more difficult.

.. code-block:: lean

   theorem of_A_add_mono {a1 a2 b1 b2 : ℕ} (h : A (a1 + b1) + b1 ≤ A (a2 + b2) + b2) :
       a1 + b1 ≤ a2 + b2 := by
     obtain h' | h' : _ ∨ a2 + b2 + 1 ≤ a1 + b1 := le_or_lt (a1 + b1) (a2 + b2)
     · apply h'
     rw [← not_lt] at h
     have :=
     calc A (a2 + b2) + b2
        < A (a2 + b2) + b2 + (a2 + 1) := by extra
       _ = A (a2 + b2) + (a2 + b2) + 1 := by ring
       _ = A ((a2 + b2) + 1) := by rw [A]
       _ = A (a2 + b2 + 1) := by ring
       _ ≤ A (a1 + b1) := A_mono h'
       _ ≤ A (a1 + b1) + b1 := by extra
     contradiction

We use the sequence :math:`A_n` to define the function :math:`p:\mathbb{N}^2\to \mathbb{N}` which
will be the bijection we seek:  :math:`p(a,b)=A_{a+b}+b`.

.. code-block:: lean

   def p : ℕ × ℕ → ℕ
     | (a, b) => A (a + b) + b

Finally we prove that this function :math:`p` is indeed bijective.  We set up an "intertwining"
map :math:`i` for :math:`p`, and invoke the lemma ``surjective_of_intertwining`` proved in the exercises
to :numref:`Section %s <inj_surj>`.

.. code-block:: lean

   def i : ℕ × ℕ → ℕ × ℕ
     | (0, b) => (b + 1, 0)
     | (a + 1, b) => (a, b + 1)

   theorem p_comp_i (x : ℕ × ℕ) : p (i x) = p x + 1 := by
     match x with
     | (0, b) =>
       calc p (i (0, b)) = p (b + 1, 0) := by rw [i]
         _ = A ((b + 1) + 0) + 0 := by dsimp [p]
         _ = A (b + 1) := by ring
         _ = A b + b + 1 := by rw [A]
         _ = (A (0 + b) + b) + 1 := by ring
         _ = p (0, b) + 1 := by dsimp [p]
     | (a + 1, b) =>
       calc p (i (a + 1, b)) = p (a, b + 1) := by rw [i] ; rfl -- FIXME
         _ = A (a + (b + 1)) + (b + 1) := by dsimp [p]
         _ = (A ((a + 1) + b) + b) + 1 := by ring
         _ = p (a + 1, b) + 1 := by rw [p]

   example : Bijective p := by
     constructor
     · intro (a1, b1) (a2, b2) hab
       dsimp [p] at hab
       have H : a1 + b1 = a2 + b2
       · apply le_antisymm
         · apply of_A_add_mono
           rw [hab]
         · apply of_A_add_mono
           rw [hab]
       have hb : b1 = b2
       · zify at hab ⊢
         calc (b1:ℤ) = A (a2 + b2) + b2 - A (a1 + b1) := by addarith [hab]
           _ = A (a2 + b2) + b2 - A (a2 + b2) := by rw [H]
           _ = b2 := by ring
       constructor
       · zify at hb H ⊢
         addarith [H, hb]
       · apply hb
     · apply surjective_of_intertwining (x0 := (0, 0)) (i := i)
       · calc p (0, 0) = A (0 + 0) + 0 := by dsimp [p]
           _ = A 0 := by ring
           _ = 0 := by rw [A]
       · intro x
         apply p_comp_i

Exercises
~~~~~~~~~

1. Consider the function :math:`(r,s)\mapsto (s, r-s)` from :math:`\mathbb{Q}^2` to
   :math:`\mathbb{Q}^2`.
   Show that this function is bijective.

   .. code-block:: lean

      example : Bijective (fun ((r, s) : ℚ × ℚ) ↦ (s, r - s)) := by
        rw [bijective_iff_exists_inverse]
        sorry

2. Consider the function :math:`(x,y)\mapsto x-2y-1` from :math:`\mathbb{Z}^2` to
   :math:`\mathbb{Z}`.
   Show that this function is

   1. not injective;
   2. surjective.

   .. code-block:: lean

      example : ¬ Injective (fun ((x, y) : ℤ × ℤ) ↦ x - 2 * y - 1) := by
        sorry

   .. code-block:: lean

      example : Surjective (fun ((x, y) : ℤ × ℤ) ↦ x - 2 * y - 1) := by
        sorry

3. Consider the function :math:`(x,y)\mapsto x^2+y^2` from :math:`\mathbb{Q}^2` to
   :math:`\mathbb{Q}`.
   Show that this function is not surjective.

   .. code-block:: lean

      example : ¬ Surjective (fun ((x, y) : ℚ × ℚ) ↦ x ^ 2 + y ^ 2) := by
        sorry

4. Consider the function :math:`(x,y)\mapsto x^2-y^2` from :math:`\mathbb{Q}^2` to
   :math:`\mathbb{Q}`.
   Show that this function is surjective.

   .. code-block:: lean

      example : Surjective (fun ((x, y) : ℚ × ℚ) ↦ x ^ 2 - y ^ 2) := by
        sorry

5. Consider the function :math:`(a,b)\mapsto a^b` from :math:`\mathbb{Q}× \mathbb{N}` to
   :math:`\mathbb{Q}`. Show that this function is surjective.

   .. code-block:: lean

      example : Surjective (fun ((a, b) : ℚ × ℕ) ↦ a ^ b) := by
        sorry

6. Consider the function :math:`(x,y,z)\mapsto (x+y+z,x+2y+3z)` from  :math:`\mathbb{R}^3` to
   :math:`\mathbb{R}^2`. Show that this function is not injective.

   .. code-block:: lean

      example : ¬ Injective
          (fun ((x, y, z) : ℝ × ℝ × ℝ) ↦ (x + y + z, x + 2 * y + 3 * z)) := by
        sorry

7. Consider the function :math:`(x,y)\mapsto (x+y,x+2y, x+3y)` from  :math:`\mathbb{R}^2` to
   :math:`\mathbb{R}^3`. Show that this function is injective.

   .. code-block:: lean

      example : Injective (fun ((x, y) : ℝ × ℝ) ↦ (x + y, x + 2 * y, x + 3 * y)) := by
        sorry

8. Consider the function :math:`h:\mathbb{R}^3\to \mathbb{R}^3` defined by,
   :math:`h(x,y,z)=(y,z,x)`.  Show that :math:`h\circ h\circ h=\operatorname{Id}_\mathbb{R}`.

   .. code-block:: lean

      def h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
        | (x, y, z) => (y, z, x)

      example : h ∘ h ∘ h = id := by
        sorry
