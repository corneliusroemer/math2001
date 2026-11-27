.. _shortcut:

A shortcut
----------

A few of the problems we've solved so far would have been easy to solve by eye.  Like
:numref:`Example %s <easy_eq>`, for example:

.. admonition:: Problem

   Let :math:`x` be an integer and suppose that :math:`x+4=2`.  Show that
   :math:`x=-2`.

We solved it with the calculation

.. math::

   x&=(x+4)-4\\
   &=2-4\\
   &=-2,

but honestly this seems kind of overkill.

For the purposes of this book, let's draw the line as follows: if a fact can be deduced from
another fact simply by adding/subtracting terms from both sides (no multiplication/division/etc),
then there is no need to write out a full proof by calculation.

For use in Lean, I've provided a tactic ``addarith`` which carries out simple deductions like this.
Here's how to use it in the example above:

.. code-block:: lean

   example {x : ℤ} (h1 : x + 4 = 2) : x = -2 := by addarith [h1]

And here are a few more deductions which just involve adding/subtracting terms, and for which
therefore we will not require an explicit proof by calculation:

* If :math:`a-2b=1`, then :math:`a=2b+1`.

  .. code-block:: lean

     example {a b : ℤ} (ha : a - 2 * b = 1) : a = 2 * b + 1 := by addarith [ha]

* If :math:`x=2` and :math:`y ^ 2 = -7`, then :math:`x+y^2=-5`.

  .. code-block:: lean

     example {x y : ℚ} (hx : x = 2) (hy : y ^ 2 = -7) : x + y ^ 2 = -5 :=
       calc
         x + y ^ 2 = x - 7 := by addarith [hy]
         _ = -5 := by addarith [hx]

It is also fine to do this for inequalities, if all that's involved in the inequality deduction is
adding/subtracting terms.  For example,

* if :math:`t=4-st`, then :math:`t+st>0`.

  .. code-block:: lean

     example {s t : ℝ} (h : t = 4 - s * t) : t + s * t > 0 := by addarith [h]

* if :math:`m \le 8 - n`, then :math:`10>m+n`.

  .. code-block:: lean

     example {m n : ℝ} (h1 : m ≤ 8 - n) : 10 > m + n := by addarith [h1]

But in :numref:`Example %s <eq_with_div>` there was a deduction which required a division, not just
addition and subtraction: if :math:`3w+1=4`, then :math:`w=1`.

.. math::

   w&=\frac{3w+1}{3}-\frac{1}{3}\\
   &=\frac{4}{3}-\frac{1}{3}\\
   &=1.

We'll still require that this kind of proof be written out in full.

Check that ``addarith`` can't verify this deduction.

.. code-block:: lean

   example {w : ℚ} (h1 : 3 * w + 1 = 4) : w = 1 := sorry
