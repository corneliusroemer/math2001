.. _pascal:

Pascal's triangle
-----------------

.. _pascal_def:

Definition
~~~~~~~~~~

Consider the family of natural numbers :math:`(P_{a,b})` defined recursively by,

   .. math::

      \text{for }a:\mathbb{N},\quad P_{a,0}&=1 \\
      \text{for }b:\mathbb{N},\quad P_{0,b+1}&=1 \\
      \text{for }a,b:\mathbb{N},\quad P_{a+1,b+1} &= P_{a+1,b}+P_{a,b+1}.

This definition is *well-founded* because each step of the definition depends only on previous terms
:math:`P_{a,b}` for which the expression :math:`a+b` is strictly smaller.

Here is how this looks in Lean, with the well-foundedness explanation expressed using the syntax
``termination_by``.

.. code-block:: lean

   def pascal : ℕ → ℕ → ℕ
     | a, 0 => 1
     | 0, b + 1 => 1
     | a + 1, b + 1 => pascal (a + 1) b + pascal a (b + 1)
   termination_by _ a b => a + b

As usual, Lean can work out any value of the function we ask for.  For example,

.. code-block:: lean

   #eval pascal 2 4 -- infoview displays `15`

Here are all the values for :math:`a` and :math:`b` from 0 to 5.

.. _pascal_triangle_table:

.. list-table:: Values of the recursively defined function ``pascal``
   :widths: 14 14 14 14 14 14 14
   :header-rows: 1
   :stub-columns: 1

   * -
     - 0
     - 1
     - 2
     - 3
     - 4
     - 5
   * - 0
     - 1
     - 1
     - 1
     - 1
     - 1
     - 1
   * - 1
     - 1
     - 2
     - 3
     - 4
     - 5
     - 6
   * - 2
     - 1
     - 3
     - 6
     - 10
     - 15
     - 21
   * - 3
     - 1
     - 4
     - 10
     - 20
     - 35
     - 56
   * - 4
     - 1
     - 5
     - 15
     - 35
     - 70
     - 126
   * - 5
     - 1
     - 6
     - 21
     - 56
     - 126
     - 252

Check your understanding of the definition by re-calculating a few of these values from scratch.

The conventional visualization of the function ``pascal`` is in a rotated version of the above
table, as a triangle.

.. only:: html

   .. figure:: /_static/pascal.gif

      Pascal's triangle (image credit:
      `Wikimedia Commons <https://commons.wikimedia.org/wiki/File:PascalTriangleAnimated2.gif>`_)

.. only:: latex

   .. _pascal_pic:

   .. figure:: /_static/pascal2.png
      :width: 60%

      Pascal's triangle (image credit: `Wikimedia Commons <https://commons.wikimedia.org/wiki/File:PascalTriangleAnimated2.gif>`__)

.. _pascal_bound:

Example
~~~~~~~

.. admonition:: Theorem

   For all natural numbers :math:`a` and :math:`b`, :math:`P_{a,b} \le (a+b)!`.

.. admonition:: Proof

   We prove this by strong induction relative to the expression :math:`a+b`.

   By an exercise in :numref:`Section %s <recurrences>`, factorials are always :math:`\geq 1`, so
   for all :math:`a`,

   .. math::

      P_{a,0}&=1\\
      &\le (a+0)!,

   and for all :math:`b`,

   .. math::

      P_{0,b+1}&=1\\
      &\le (0+(b+1))!.

   Now let :math:`a` and :math:`b` be natural numbers and suppose that for all :math:`x` and
   :math:`y` with :math:`x+y<(a+1)+(b+1)`, it is true that :math:`P_{x,y} \le (x+y)!`.  Then in
   particular

   .. math::

      P_{a+1,b} &\le ((a+1)+b)!\\
      P_{a,b+1} &\le (a+(b+1))!.

   So

   .. math::

      P_{a + 1,b + 1} &= P_{a + 1, b} + P_{a, b + 1}\\
        & \le (a + 1 + b) ! + (a + (b + 1)) !\\
        & \le (a + b)  (a + b + 1) ! + (a + 1 + b) ! + (a + (b + 1)) ! \\
        & = ((a + b + 1) + 1) (a + b + 1)! \\
        & = ((a + b + 1) + 1)! \\
        & = (a + 1 + (b + 1))!.

.. code-block:: lean

   theorem pascal_le (a b : ℕ) : pascal a b ≤ (a + b)! := by
     match a, b with
     | a, 0 =>
         calc pascal a 0 = 1 := by rw [pascal]
           _ ≤ (a + 0)! := by apply factorial_pos
     | 0, b + 1 =>
         calc pascal 0 (b + 1) = 1 := by rw [pascal]
           _ ≤ (0 + (b + 1))! := by apply factorial_pos
     | a + 1, b + 1 =>
         have IH1 := pascal_le (a + 1) b -- inductive hypothesis
         have IH2 := pascal_le a (b + 1) -- inductive hypothesis
         calc pascal (a + 1) (b + 1) = pascal (a + 1) b + pascal a (b + 1) := by rw [pascal]
           _ ≤ (a + 1 + b) ! + (a + (b + 1)) ! := by rel [IH1, IH2]
           _ ≤ (a + b) * (a + b + 1) ! + (a + 1 + b) ! + (a + (b + 1)) !  := by extra
           _ = ((a + b + 1) + 1) * (a + b + 1)! := by ring
           _ = ((a + b + 1) + 1)! := by rw [factorial, factorial, factorial]
           _ = (a + 1 + (b + 1))! := by ring
   termination_by _ a b => a + b

Example
~~~~~~~

With a more delicate calculation, we can improve the bound in :numref:`Example %s <pascal_bound>` to
an exact formula.

.. admonition:: Theorem

   For all natural numbers :math:`a` and :math:`b`, :math:`P_{a,b} \ a! \ b!= (a+b)!`.

.. admonition:: Proof

   We prove this by strong induction relative to the expression :math:`a+b`.

   For all :math:`a`,

   .. math::

      P_{a,0} \ a! \ 0! &=1 \cdot a! \cdot 1\\
      &= (a+0)!,

   and for all :math:`b`,

   .. math::

      P_{0,b+1} \ 0! \ (b+1)! &=1 \cdot 1 \cdot (b+1)!\\
      &= (0+(b+1))!.

   Now let :math:`a` and :math:`b` be natural numbers and suppose that for all :math:`x` and
   :math:`y` with :math:`x+y<(a+1)+(b+1)`, it is true that :math:`P_{x,y} \ x! \ y! = (x+y)!`.  Then
   in particular

   .. math::

      P_{a+1,b} \ (a+1)! \ b! &= ((a+1)+b)!\\
      P_{a,b+1} \ a! \ (b+1)! &= (a+(b+1))!.

   So

   .. math::

      P_{a + 1, b + 1} \ (a + 1)! \ (b + 1)!
      & = (P_{a + 1, b} + P_{a, b + 1}) \ (a + 1)! \ (b + 1)! \\
      & = P_{a + 1, b} \ (a + 1)! \ (b + 1)!
          + P_{ a, b + 1} \ (a + 1)! \ (b + 1)! \\
      & = P_{a + 1, b} \ (a + 1)! \ ((b + 1)  b !)
          + P_{a, b + 1}  ((a + 1)  a !) \ (b + 1)! \\
      & = (b + 1) (P_{a + 1, b} \ (a + 1)! \ b !)
          + (a + 1) (P_{a, b + 1} \ a ! \ (b + 1)!) \\
      & = (b + 1)  ((a + 1) + b) !
          + (a + 1)  (a + (b + 1)) ! \\
      & = ((1 + a + b) + 1)  (1 + a + b) ! \\
      & = ((1 + a + b) + 1) ! \\
      & = ((a + 1) + (b + 1)) !.

.. code-block:: lean

   theorem pascal_eq (a b : ℕ) : pascal a b * a ! * b ! = (a + b)! := by
     match a, b with
     | a, 0 =>
       calc pascal _ 0 * a ! * 0! = 1 * a ! * 0! := by rw [pascal]
         _ = 1 * a ! * 1 := by rw [factorial]
         _ = (a + 0)! := by ring
     | 0, b + 1 =>
       calc pascal 0 (b + 1) * 0 ! * (b + 1)! = 1 * 0 ! * (b + 1)! := by rw [pascal]
         _ = 1 * 1 * (b + 1)! := by rw [factorial, factorial]
         _ = (0 + (b + 1))! := by ring
     | a + 1, b + 1 =>
       have IH1 := pascal_eq (a + 1) b -- inductive hypothesis
       have IH2 := pascal_eq a (b + 1) -- inductive hypothesis
       calc
         pascal (a + 1) (b + 1) * (a + 1)! * (b + 1)!
           = (pascal (a + 1) b + pascal a (b + 1)) * (a + 1)! * (b + 1)! := by rw [pascal]
         _ = pascal (a + 1) b * (a + 1)! * (b + 1)!
             + pascal a (b + 1) * (a + 1)! * (b + 1)! := by ring
         _ = pascal (a + 1) b * (a + 1)! * ((b + 1) * b !)
             + pascal a (b + 1) * ((a + 1) * a !) * (b + 1)! := by rw [factorial, factorial]
         _ = (b + 1) * (pascal (a + 1) b * (a + 1)! * b !)
             + (a + 1) * (pascal a (b + 1) * a ! * (b + 1)!) := by ring
         _ = (b + 1) * ((a + 1) + b) !
             + (a + 1) * (a + (b + 1)) ! := by rw [IH1, IH2]
         _ = ((1 + a + b) + 1) * (1 + a + b) ! := by ring
         _ = ((1 + a + b) + 1) ! := by rw [factorial]
         _ = ((a + 1) + (b + 1)) ! := by ring
   termination_by _ a b => a + b

.. admonition:: Corollary

   For all natural numbers :math:`a` and :math:`b`,

   .. math::

      P_{a,b}=\frac{(a+b)!}{a! \ b!}.

This fact is a trivial rearrangement of the theorem above, but the Lean proof is more complicated,
due to issues with division, which in this book we largely avoid.  Don't sweat the details here,
or the two unfamiliar tactics ``field_simp`` and ``norm_cast``.

.. code-block:: lean

   example (a b : ℕ) : (pascal a b : ℚ) = (a + b)! / (a ! * b !) := by
     have ha := factorial_pos a
     have hb := factorial_pos b
     field_simp [ha, hb]
     norm_cast
     calc pascal a b * (a ! * b !) = pascal a b * a ! * b ! := by ring
       _ = (a + b)! := by apply pascal_eq

Exercises
~~~~~~~~~

1. Prove that for all natural numbers :math:`a` and :math:`b`, :math:`P_{a,b} =P_{b,a}`.

   .. code-block:: lean

      theorem pascal_symm (m n : ℕ) : pascal m n = pascal n m := by
        match m, n with
        | 0, 0 => sorry
        | a + 1, 0 => sorry
        | 0, b + 1 => sorry
        | a + 1, b + 1 => sorry
      termination_by _ a b => a + b

2. Prove using simple induction that for all natural numbers :math:`a`, :math:`P_{a,1} =a+1`.

   .. code-block:: lean

      example (a : ℕ) : pascal a 1 = a + 1 := by
        sorry
