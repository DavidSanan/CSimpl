/*
 * Copyright 2014, NICTA
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * @TAG(NICTA_BSD)
 */

int a;
int f (void){  
  int x;
  int *j;
  x = 0;
  *j = 0;
  if (x) { 
    x=x+1;
  }
  else {
    x = x +1;
  };
  await (x>0) { x++;}
  for (x=0; x<10; x++){ 
    x = x + 1;
  }
  return x; 
}
 /* int f (int i)
{
  return i + 1;
}

int g(char c)
{
  return f(c + 3);
} */
